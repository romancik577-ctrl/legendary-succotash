#!/usr/bin/env python3
"""
SeedVault: Безопасное хранилище BIP-39 seed-фраз с поддержкой SSS, Post-Quantum KEM и GUI.
Лицензия: MIT / Apache-2.0
"""

import sys
import os
import json
import base64
import argparse
import datetime
import gc
from typing import List, Tuple, Dict, Any, Optional

# Стандартные AEAD примитивы
from cryptography.hazmat.primitives.ciphers.aead import AESGCM, AESGCMSIV, ChaCha20Poly1305
from cryptography.hazmat.primitives.kdf.pbkdf2 import PBKDF2HMAC
from cryptography.hazmat.primitives import hashes
from cryptography.exceptions import InvalidTag

# Опциональные зависимости с проверкой доступности
try:
    from cryptography.hazmat.primitives.asymmetric import mlkem

    HAS_MLKEM = True
except ImportError:
    HAS_MLKEM = False

try:
    from argon2.low_level import hash_secret_raw, Type

    HAS_ARGON2 = True
except ImportError:
    HAS_ARGON2 = False

try:
    from Crypto.Cipher import ChaCha20_Poly1305 as PyCryptoChaCha20Poly1305

    HAS_PYCRYPTODOME = True
except ImportError:
    HAS_PYCRYPTODOME = False

try:
    from mnemonic import Mnemonic

    HAS_MNEMONIC = True
except ImportError:
    HAS_MNEMONIC = False

_random_bytes_source = os.urandom


def get_random_bytes(n: int) -> bytes:
    return _random_bytes_source(n)


def clear_buffer(buf: bytearray) -> None:
    """Безопасное обнуление буфера в памяти."""
    for i in range(len(buf)):
        buf[i] = 0


# =====================================================================
# Математика GF(256) и разделение секрета Шамира (SSS)
# =====================================================================

class GF256:
    EXP = [0] * 512
    LOG = [0] * 256
    _initialized = False

    @classmethod
    def _init(cls) -> None:
        if cls._initialized:
            return
        x = 1
        for i in range(255):
            cls.EXP[i] = x
            cls.LOG[x] = i
            x = (x << 1) ^ (0x11d if x & 0x80 else 0)
        for i in range(255, 512):
            cls.EXP[i] = cls.EXP[i - 255]
        cls._initialized = True

    @classmethod
    def add(cls, a: int, b: int) -> int:
        return a ^ b

    @classmethod
    def mul(cls, a: int, b: int) -> int:
        cls._init()
        if a == 0 or b == 0:
            return 0
        return cls.EXP[cls.LOG[a] + cls.LOG[b]]

    @classmethod
    def div(cls, a: int, b: int) -> int:
        cls._init()
        if b == 0:
            raise ZeroDivisionError("GF(256) деление на ноль.")
        if a == 0:
            return 0
        return cls.EXP[cls.LOG[a] - cls.LOG[b] + 255]

    @classmethod
    def eval_poly(cls, poly: List[int], x: int) -> int:
        result = 0
        for coef in reversed(poly):
            result = cls.mul(result, x) ^ coef
        return result

    @classmethod
    def interpolate(cls, shares: List[Tuple[int, int]], x_reconstruct: int = 0) -> int:
        cls._init()
        secret = 0
        for i, (x_i, y_i) in enumerate(shares):
            li = 1
            for j, (x_j, _) in enumerate(shares):
                if i != j:
                    num = cls.add(x_reconstruct, x_j)
                    den = cls.add(x_i, x_j)
                    li = cls.mul(li, cls.div(num, den))
            secret = cls.add(secret, cls.mul(y_i, li))
        return secret


class ShamirSecretSharing:
    @staticmethod
    def split(secret: bytes, n: int, k: int) -> List[Tuple[int, bytes]]:
        if k > n:
            raise ValueError("Порог k не может превышать общее число долей n.")
        if k < 1 or n < 1:
            raise ValueError("k and n должны быть больше 0.")
        if n > 255:
            raise ValueError("Максимальное число долей n в GF(256) равно 255.")

        shares = {x: bytearray() for x in range(1, n + 1)}
        for byte in secret:
            poly = [byte] + [int(get_random_bytes(1)[0]) for _ in range(k - 1)]
            for x in range(1, n + 1):
                shares[x].append(GF256.eval_poly(poly, x))

        return [(x, bytes(shares[x])) for x in range(1, n + 1)]

    @staticmethod
    def combine(shares: List[Tuple[int, bytes]]) -> bytes:
        if not shares:
            raise ValueError("Доли отсутствуют.")

        unique_shares: Dict[int, bytes] = {}
        for x, s_bytes in shares:
            if x in unique_shares:
                if unique_shares[x] != s_bytes:
                    raise ValueError(f"Конфликтные данные для доли {x}.")
            else:
                unique_shares[x] = s_bytes

        unique_list = list(unique_shares.items())
        length = len(unique_list[0][1])
        if any(len(s_bytes) != length for _, s_bytes in unique_list):
            raise ValueError("Размерность долей различается.")

        secret = bytearray()
        for byte_idx in range(length):
            byte_shares = [(x, s_bytes[byte_idx]) for x, s_bytes in unique_list]
            secret.append(GF256.interpolate(byte_shares, 0))
        return bytes(secret)


# =====================================================================
# BIP-39 Менеджер
# =====================================================================

class Bip39Manager:
    @staticmethod
    def generate(words_count: int = 24) -> str:
        if not HAS_MNEMONIC:
            raise ImportError("Требуется библиотека 'mnemonic'. Установите: pip install mnemonic")
        strength_map = {12: 128, 18: 192, 24: 256}
        if words_count not in strength_map:
            raise ValueError("Допускается только длина в 12, 18 или 24 слова.")
        mnemo = Mnemonic("english")
        return mnemo.generate(strength=strength_map[words_count])

    @staticmethod
    def validate(mnemonic_str: str) -> bool:
        if not HAS_MNEMONIC:
            raise ImportError("Требуется библиотека 'mnemonic'. Установите: pip install mnemonic")
        mnemo = Mnemonic("english")
        clean_words = " ".join(mnemonic_str.strip().split())
        return mnemo.check(clean_words)

    @staticmethod
    def mnemonic_to_entropy(mnemonic_str: str) -> bytes:
        if not HAS_MNEMONIC:
            raise ImportError("Требуется библиотека 'mnemonic'. Установите: pip install mnemonic")
        mnemo = Mnemonic("english")
        clean_words = " ".join(mnemonic_str.strip().split())
        if not mnemo.check(clean_words):
            raise ValueError("Невалидная seed-фраза или ошибка контрольной суммы BIP-39.")
        return mnemo.to_entropy(clean_words)

    @staticmethod
    def entropy_to_mnemonic(entropy: bytes) -> str:
        if not HAS_MNEMONIC:
            raise ImportError("Требуется библиотека 'mnemonic'. Установите: pip install mnemonic")
        mnemo = Mnemonic("english")
        return mnemo.to_mnemonic(entropy)


# =====================================================================
# Функции деривации ключей и криптография
# =====================================================================

class KDFManager:
    @staticmethod
    def derive_key(
            password: str,
            salt: bytes,
            algorithm: str = "argon2id",
            memory_kib: int = 65536,
            time_cost: int = 3,
            parallelism: int = 2,
            iterations: int = 200000
    ) -> bytes:
        if algorithm == "argon2id":
            if not HAS_ARGON2:
                raise ImportError("Требуется модуль 'argon2-cffi'. Установите: pip install argon2-cffi")
            return hash_secret_raw(
                secret=password.encode("utf-8"),
                salt=salt,
                time_cost=time_cost,
                memory_cost=memory_kib,
                parallelism=parallelism,
                hash_len=32,
                type=Type.ID
            )
        elif algorithm == "pbkdf2":
            kdf = PBKDF2HMAC(
                algorithm=hashes.SHA512(),
                length=32,
                salt=salt,
                iterations=iterations,
            )
            return kdf.derive(password.encode("utf-8"))
        else:
            raise ValueError(f"Неподдерживаемый KDF алгоритм: {algorithm}")


class AEADCipher:
    @staticmethod
    def encrypt(algorithm: str, key: bytes, nonce: bytes, plaintext: bytes, aad: bytes = b"") -> bytes:
        if len(key) != 32:
            raise ValueError("Длина симметричного ключа должна быть строго 32 байта.")

        if algorithm == "aes-256-gcm":
            if len(nonce) != 12:
                raise ValueError("Неверная длина nonce для AES-GCM (требуется 12 байт).")
            return AESGCM(key).encrypt(nonce, plaintext, aad)

        elif algorithm == "aes-256-gcm-siv":
            if len(nonce) != 12:
                raise ValueError("Неверная длина nonce для AES-GCM-SIV (требуется 12 байт).")
            return AESGCMSIV(key).encrypt(nonce, plaintext, aad)

        elif algorithm == "chacha20-poly1305":
            if len(nonce) != 12:
                raise ValueError("Неверная длина nonce для ChaCha20-Poly1305 (требуется 12 байт).")
            return ChaCha20Poly1305(key).encrypt(nonce, plaintext, aad)

        elif algorithm == "xchacha20-poly1305":
            if len(nonce) != 24:
                raise ValueError("Неверная длина nonce для XChaCha20-Poly1305 (требуется 24 байта).")
            if not HAS_PYCRYPTODOME:
                raise ImportError("Требуется библиотека 'pycryptodome' для поддержки XChaCha20-Poly1305.")
            cipher = PyCryptoChaCha20Poly1305.new(key=key, nonce=nonce)
            if aad:
                cipher.update(aad)
            ct, tag = cipher.encrypt_and_digest(plaintext)
            return ct + tag
        else:
            raise ValueError(f"Неподдерживаемый симметричный шифр: {algorithm}")

    @staticmethod
    def decrypt(algorithm: str, key: bytes, nonce: bytes, ciphertext: bytes, aad: bytes = b"") -> bytes:
        if len(key) != 32:
            raise ValueError("Длина симметричного ключа должна быть строго 32 байта.")

        try:
            if algorithm == "aes-256-gcm":
                return AESGCM(key).decrypt(nonce, ciphertext, aad)

            elif algorithm == "aes-256-gcm-siv":
                return AESGCMSIV(key).decrypt(nonce, ciphertext, aad)

            elif algorithm == "chacha20-poly1305":
                return ChaCha20Poly1305(key).decrypt(nonce, ciphertext, aad)

            elif algorithm == "xchacha20-poly1305":
                if not HAS_PYCRYPTODOME:
                    raise ImportError("Требуется библиотека 'pycryptodome' для поддержки XChaCha20-Poly1305.")
                if len(ciphertext) < 16:
                    raise ValueError("Неверная длина зашифрованного пакета (слишком короткий).")
                ct_payload = ciphertext[:-16]
                tag = ciphertext[-16:]
                cipher = PyCryptoChaCha20Poly1305.new(key=key, nonce=nonce)
                if aad:
                    cipher.update(aad)
                try:
                    return cipher.decrypt_and_verify(ct_payload, tag)
                except ValueError as e:
                    raise InvalidTag("Ошибка аутентификации в XChaCha20-Poly1305.") from e
            else:
                raise ValueError(f"Неподдерживаемый симметричный шифр: {algorithm}")

        except (InvalidTag, ValueError) as e:
            raise ValueError("Аутентификация провалена. Данные повреждены или указан неверный ключ/пароль.") from e


class MLKEMManager:
    @staticmethod
    def is_supported() -> bool:
        return HAS_MLKEM

    @staticmethod
    def get_classes(algorithm: str) -> Tuple[Any, Any]:
        if not HAS_MLKEM:
            raise ImportError("ML-KEM/Kyber не поддерживается текущей версией библиотеки 'cryptography'.")
        algo_clean = algorithm.lower().replace("-", "")
        if "kyber" in algo_clean:
            algo_clean = algo_clean.replace("kyber", "mlkem")

        if algo_clean == "mlkem768":
            return mlkem.MLKEM768PrivateKey, mlkem.MLKEM768PublicKey
        elif algo_clean == "mlkem1024":
            return mlkem.MLKEM1024PrivateKey, mlkem.MLKEM1024PublicKey
        else:
            raise ValueError(
                f"Неподдерживаемый алгоритм ML-KEM/Kyber: {algorithm}. FIPS 203 поддерживает только уровни 768 и 1024.")

    @classmethod
    def generate_keypair(cls, algorithm: str) -> Tuple[bytes, bytes]:
        priv_class, _ = cls.get_classes(algorithm)
        priv_key = priv_class.generate()
        pub_key = priv_key.public_key()
        return priv_key.private_bytes_raw(), pub_key.public_bytes_raw()

    @classmethod
    def encapsulate(cls, algorithm: str, pubkey_bytes: bytes) -> Tuple[bytes, bytes]:
        _, pub_class = cls.get_classes(algorithm)
        public_key = pub_class.from_public_bytes(pubkey_bytes)
        shared_secret, ciphertext = public_key.encapsulate()
        return shared_secret, ciphertext

    @classmethod
    def decapsulate(cls, algorithm: str, privkey_bytes: bytes, ciphertext: bytes) -> bytes:
        priv_class, _ = cls.get_classes(algorithm)
        private_key = priv_class.from_seed_bytes(privkey_bytes)
        return private_key.decapsulate(ciphertext)


# =====================================================================
# Вспомогательные функции парсинга и форматирования долей
# =====================================================================

def encode_share(x: int, data: bytes, format_mnemonic: bool = True) -> str:
    if format_mnemonic and HAS_MNEMONIC:
        try:
            mnemonic_phrase = Bip39Manager.entropy_to_mnemonic(data)
            return f"{x:02x}-{mnemonic_phrase}"
        except Exception:
            pass
    return f"{x:02x}-{data.hex()}"


def decode_share(share_str: str) -> Tuple[int, bytes]:
    share_str = share_str.strip()
    if "-" not in share_str:
        raise ValueError("Неверный формат доли секрета. Шаблон: '<id_hex>-<данные>'.")
    id_part, data_part = share_str.split("-", 1)
    try:
        x = int(id_part, 16)
    except ValueError as e:
        raise ValueError(f"Неверное HEX значение идентификатора доли: {id_part}") from e

    data_words = data_part.strip().split()
    if len(data_words) in [12, 18, 24] and HAS_MNEMONIC:
        try:
            data = Bip39Manager.mnemonic_to_entropy(data_part)
            return x, data
        except Exception:
            pass
    try:
        data = bytes.fromhex(data_part.strip())
        return x, data
    except ValueError as e:
        raise ValueError("Не удалось распарсить тело доли как BIP-39 фразу или HEX строку.") from e


# =====================================================================
# Сериализация и текстовый бронеконтейнер (Armor/Base64)
# =====================================================================

def get_metadata_aad(algorithm: str, sss_params: Optional[Dict[str, Any]] = None) -> bytes:
    """Генерация детерминированного AAD для предотвращения подмены метаданных."""
    meta = {
        "version": "1.0.0",
        "algorithm": algorithm,
    }
    if sss_params:
        meta["sss_params"] = sss_params
    return json.dumps(meta, sort_keys=True).encode("utf-8")


def armor_data(data_str: str) -> str:
    b64_data = base64.b64encode(data_str.encode("utf-8")).decode("utf-8")
    wrapped = "\n".join(b64_data[i:i + 64] for i in range(0, len(b64_data), 64))
    return f"-----BEGIN SEED PACKAGE-----\n{wrapped}\n-----END SEED PACKAGE-----"


def dearmor_data(armored_str: str) -> str:
    armored_str = armored_str.strip()
    if "-----BEGIN SEED PACKAGE-----" in armored_str:
        parts = armored_str.split("-----BEGIN SEED PACKAGE-----")[1].split("-----END SEED PACKAGE-----")
        body = parts[0].replace("\n", "").replace("\r", "").strip()
        return base64.b64decode(body).decode("utf-8")
    return armored_str


# =====================================================================
# Сверхзащищенный GUI на базе чистого Tkinter (Zero External engines)
# =====================================================================

def launch_gui() -> None:
    try:
        import tkinter as tk
        from tkinter import ttk, messagebox, filedialog
    except ImportError:
        print("[-] Ошибка: Пакет Tkinter не установлен на этой системе.", file=sys.stderr)
        sys.exit(1)

    # Цветовая схема "Dark Cyber"
    BG_DARK = "#121212"
    BG_CARD = "#1E1E1E"
    ACCENT_GREEN = "#00E676"
    TEXT_WHITE = "#FFFFFF"
    TEXT_MUTED = "#B0BEC5"
    ENTRY_BG = "#2A2A2A"
    BORDER_COLOR = "#333333"

    root = tk.Tk()
    root.title("SeedVault Secure PQ/SSS Vault")
    root.geometry("900x700")
    root.configure(bg=BG_DARK)

    # Применение единых стилей ttk
    style = ttk.Style()
    style.theme_use("clam")
    style.configure("TNotebook", background=BG_DARK, borderwidth=0)
    style.configure("TNotebook.Tab", background=BG_CARD, foreground=TEXT_MUTED, padding=[15, 5], font=("Consolas", 10))
    style.map("TNotebook.Tab", background=[("selected", BG_DARK)], foreground=[("selected", ACCENT_GREEN)])
    style.configure("TFrame", background=BG_DARK)

    # Хелпер для очистки буфера с задержкой (clipboard auto-clear)
    def secure_copy(text: str, label_widget: tk.Label) -> None:
        root.clipboard_clear()
        root.clipboard_append(text)
        label_widget.config(text="[+] Скопировано. Буфер очистится через 15 секунд.", fg=ACCENT_GREEN)

        def wipe() -> None:
            try:
                if root.clipboard_get() == text:
                    root.clipboard_clear()
                    label_widget.config(text="[*] Буфер обмена очищен в целях безопасности.", fg=TEXT_MUTED)
            except Exception:
                pass

        root.after(15000, wipe)

    notebook = ttk.Notebook(root)
    notebook.pack(fill="both", expand=True, padx=10, pady=10)

    # -----------------------------------------------------------------
    # ТАБ 1: Генерация и Разделение (SSS)
    # -----------------------------------------------------------------
    tab_gen = ttk.Frame(notebook)
    notebook.add(tab_gen, text="Генерация & SSS")

    # Контейнер для отображения seed-фразы
    gen_seed_val = ""
    generated_shares: List[str] = []

    def on_generate() -> None:
        nonlocal gen_seed_val
        try:
            length = int(len_var.get())
            gen_seed_val = Bip39Manager.generate(length)
            seed_text_box.config(state="normal")
            seed_text_box.delete("1.0", "end")
            seed_text_box.insert("1.0", gen_seed_val if show_seed_var.get() else "• " * length)
            seed_text_box.config(state="disabled")
            gen_status.config(text="[+] Фраза успешно сгенерирована.", fg=ACCENT_GREEN)
        except Exception as ex:
            messagebox.showerror("Ошибка", str(ex))

    def toggle_seed_visibility() -> None:
        if not gen_seed_val:
            return
        length = int(len_var.get())
        seed_text_box.config(state="normal")
        seed_text_box.delete("1.0", "end")
        seed_text_box.insert("1.0", gen_seed_val if show_seed_var.get() else "• " * length)
        seed_text_box.config(state="disabled")

    def on_split() -> None:
        nonlocal gen_seed_val, generated_shares
        if not gen_seed_val:
            messagebox.showwarning("Внимание", "Сначала сгенерируйте или введите seed-фразу.")
            return
        try:
            n = int(n_entry.get())
            k = int(k_entry.get())
            entropy = Bip39Manager.mnemonic_to_entropy(gen_seed_val)
            shares = ShamirSecretSharing.split(entropy, n, k)

            generated_shares.clear()
            shares_listbox.delete(0, "end")
            for x, s_bytes in shares:
                share_str = encode_share(x, s_bytes, format_mnemonic=shares_mnemonic_var.get())
                generated_shares.append(share_str)
                shares_listbox.insert("end", f"Доля {x:02x}: {share_str[:30]}...")

            gen_status.config(text=f"[+] Секрет успешно разделен на {n} долей (порог {k}).", fg=ACCENT_GREEN)

            # Очистка энтропии
            entropy_mut = bytearray(entropy)
            clear_buffer(entropy_mut)
        except Exception as ex:
            messagebox.showerror("Ошибка", str(ex))

    def copy_selected_share() -> None:
        try:
            idx = shares_listbox.curselection()[0]
            secure_copy(generated_shares[idx], gen_status)
        except IndexError:
            messagebox.showwarning("Внимание", "Выберите долю из списка для копирования.")

    # GUI разметка таба генерации
    frame_controls = tk.Frame(tab_gen, bg=BG_CARD, bd=1, relief="flat")
    frame_controls.pack(fill="x", padx=10, pady=10)

    tk.Label(frame_controls, text="Длина seed-фразы:", bg=BG_CARD, fg=TEXT_WHITE, font=("Consolas", 10)).pack(
        side="left", padx=5)
    len_var = tk.StringVar(value="24")
    len_combo = ttk.Combobox(frame_controls, textvariable=len_var, values=["12", "18", "24"], width=5, state="readonly")
    len_combo.pack(side="left", padx=5)

    btn_gen = tk.Button(frame_controls, text="Генерировать", bg=ENTRY_BG, fg=ACCENT_GREEN, activebackground=BG_DARK,
                        activeforeground=TEXT_WHITE, relief="flat", command=on_generate, font=("Consolas", 10, "bold"))
    btn_gen.pack(side="left", padx=15)

    show_seed_var = tk.BooleanVar(value=False)
    chk_show_seed = tk.Checkbutton(frame_controls, text="Показать секрет", variable=show_seed_var, bg=BG_CARD,
                                   fg=TEXT_MUTED, selectcolor=BG_DARK, activebackground=BG_CARD,
                                   activeforeground=TEXT_WHITE, command=toggle_seed_visibility)
    chk_show_seed.pack(side="left", padx=5)

    tk.Button(frame_controls, text="Скопировать фразу", bg=ENTRY_BG, fg=TEXT_WHITE, relief="flat",
              command=lambda: secure_copy(gen_seed_val, gen_status) if gen_seed_val else None).pack(side="right",
                                                                                                    padx=5)

    # Текстовая панель seed
    seed_text_box = tk.Text(tab_gen, height=3, bg=ENTRY_BG, fg=TEXT_WHITE, insertbackground=TEXT_WHITE,
                            state="disabled", font=("Consolas", 11), relief="flat")
    seed_text_box.pack(fill="x", padx=10, pady=5)

    # Панель параметров SSS
    frame_sss = tk.Frame(tab_gen, bg=BG_CARD)
    frame_sss.pack(fill="both", expand=True, padx=10, pady=10)

    tk.Label(frame_sss, text="Разделение секрета Шамира (SSS)", bg=BG_CARD, fg=ACCENT_GREEN,
             font=("Consolas", 11, "bold")).grid(row=0, column=0, columnspan=4, sticky="w", padx=10, pady=10)

    tk.Label(frame_sss, text="Всего долей (n):", bg=BG_CARD, fg=TEXT_WHITE).grid(row=1, column=0, padx=10, pady=5,
                                                                                 sticky="e")
    n_entry = tk.Entry(frame_sss, bg=ENTRY_BG, fg=TEXT_WHITE, relief="flat", width=5, insertbackground=TEXT_WHITE)
    n_entry.insert(0, "5")
    n_entry.grid(row=1, column=1, padx=5, pady=5, sticky="w")

    tk.Label(frame_sss, text="Порог сборки (k):", bg=BG_CARD, fg=TEXT_WHITE).grid(row=1, column=2, padx=10, pady=5,
                                                                                  sticky="e")
    k_entry = tk.Entry(frame_sss, bg=ENTRY_BG, fg=TEXT_WHITE, relief="flat", width=5, insertbackground=TEXT_WHITE)
    k_entry.insert(0, "3")
    k_entry.grid(row=1, column=3, padx=5, pady=5, sticky="w")

    shares_mnemonic_var = tk.BooleanVar(value=True)
    tk.Checkbutton(frame_sss, text="Доли в формате BIP-39", variable=shares_mnemonic_var, bg=BG_CARD, fg=TEXT_MUTED,
                   selectcolor=BG_DARK, activebackground=BG_CARD).grid(row=2, column=0, columnspan=2, padx=10, pady=5,
                                                                       sticky="w")

    tk.Button(frame_sss, text="Разделить секрет", bg=ENTRY_BG, fg=ACCENT_GREEN, relief="flat", command=on_split).grid(
        row=2, column=2, columnspan=2, padx=10, pady=5, sticky="e")

    # Список полученных долей
    shares_listbox = tk.Listbox(frame_sss, bg=ENTRY_BG, fg=TEXT_WHITE, selectbackground=ACCENT_GREEN,
                                selectforeground=BG_DARK, font=("Consolas", 10), relief="flat")
    shares_listbox.grid(row=3, column=0, columnspan=4, sticky="nsew", padx=10, pady=10)
    frame_sss.grid_rowconfigure(3, weight=1)
    frame_sss.grid_columnconfigure(0, weight=1)

    tk.Button(frame_sss, text="Скопировать выбранную долю", bg=ENTRY_BG, fg=TEXT_WHITE, relief="flat",
              command=copy_selected_share).grid(row=4, column=0, columnspan=4, pady=5)

    gen_status = tk.Label(tab_gen, text="[*] Ожидание действий пользователя...", bg=BG_DARK, fg=TEXT_MUTED,
                          font=("Consolas", 9))
    gen_status.pack(fill="x", side="bottom", pady=5)

    # -----------------------------------------------------------------
    # ТАБ 2: Объединение долей SSS
    # -----------------------------------------------------------------
    tab_comb = ttk.Frame(notebook)
    notebook.add(tab_comb, text="Сборка SSS")

    comb_shares_list: List[str] = []

    def add_share_to_comb() -> None:
        val = share_entry.get().strip()
        if not val:
            return
        try:
            # Проверочный парсинг
            decode_share(val)
            comb_shares_list.append(val)
            comb_listbox.insert("end", f"Доля: {val[:45]}...")
            share_entry.delete(0, "end")
            comb_status.config(text=f"[+] Доля добавлена. Всего: {len(comb_shares_list)}", fg=ACCENT_GREEN)
        except Exception as ex:
            messagebox.showerror("Неверный формат доли", str(ex))

    def clear_comb_shares() -> None:
        comb_shares_list.clear()
        comb_listbox.delete(0, "end")
        comb_result_box.config(state="normal")
        comb_result_box.delete("1.0", "end")
        comb_result_box.config(state="disabled")
        comb_status.config(text="[*] Список долей очищен.", fg=TEXT_MUTED)

    def on_combine() -> None:
        if not comb_shares_list:
            messagebox.showwarning("Внимание", "Добавьте хотя бы одну долю.")
            return
        try:
            parsed = [decode_share(s) for s in comb_shares_list]
            entropy = ShamirSecretSharing.combine(parsed)
            mnemonic = Bip39Manager.entropy_to_mnemonic(entropy)

            comb_result_box.config(state="normal")
            comb_result_box.delete("1.0", "end")
            comb_result_box.insert("1.0", mnemonic)
            comb_result_box.config(state="disabled")
            comb_status.config(text="[+] Секрет успешно восстановлен!", fg=ACCENT_GREEN)

            # Очистка энтропии
            entropy_mut = bytearray(entropy)
            clear_buffer(entropy_mut)
        except Exception as ex:
            messagebox.showerror("Ошибка объединения", str(ex))

    # Верстка сборщика
    frame_add_share = tk.Frame(tab_comb, bg=BG_CARD)
    frame_add_share.pack(fill="x", padx=10, pady=10)

    tk.Label(frame_add_share, text="Вставьте долю секрета (<ID_HEX>-<Данные>):", bg=BG_CARD, fg=TEXT_WHITE).pack(
        anchor="w", padx=10, pady=5)
    share_entry = tk.Entry(frame_add_share, bg=ENTRY_BG, fg=TEXT_WHITE, insertbackground=TEXT_WHITE, relief="flat",
                           font=("Consolas", 10))
    share_entry.pack(fill="x", padx=10, pady=5)

    btn_add = tk.Button(frame_add_share, text="Добавить долю", bg=ENTRY_BG, fg=ACCENT_GREEN, relief="flat",
                        command=add_share_to_comb)
    btn_add.pack(side="left", padx=10, pady=5)
    tk.Button(frame_add_share, text="Очистить всё", bg=ENTRY_BG, fg=TEXT_MUTED, relief="flat",
              command=clear_comb_shares).pack(side="right", padx=10, pady=5)

    comb_listbox = tk.Listbox(tab_comb, bg=ENTRY_BG, fg=TEXT_WHITE, font=("Consolas", 10), relief="flat", height=8)
    comb_listbox.pack(fill="x", padx=10, pady=5)

    tk.Button(tab_comb, text="Восстановить исходный секрет", bg=ENTRY_BG, fg=ACCENT_GREEN, relief="flat",
              command=on_combine, font=("Consolas", 10, "bold")).pack(pady=5)

    comb_result_box = tk.Text(tab_comb, height=3, bg=ENTRY_BG, fg=ACCENT_GREEN, state="disabled", font=("Consolas", 11),
                              relief="flat")
    comb_result_box.pack(fill="x", padx=10, pady=5)

    comb_status = tk.Label(tab_comb, text="[*] Ожидание долей...", bg=BG_DARK, fg=TEXT_MUTED, font=("Consolas", 9))
    comb_status.pack(fill="x", side="bottom", pady=5)

    # -----------------------------------------------------------------
    # ТАБ 3: Шифрование
    # -----------------------------------------------------------------
    tab_enc = ttk.Frame(notebook)
    notebook.add(tab_enc, text="Шифрование")

    enc_algo_var = tk.StringVar(value="aes-256-gcm")

    def select_pubkey_path() -> None:
        path = filedialog.askopenfilename(title="Выберите публичный ключ Kyber", filetypes=[("JSON Files", "*.json")])
        if path:
            pubkey_path_entry.delete(0, "end")
            pubkey_path_entry.insert(0, path)

    def select_enc_out_path() -> None:
        path = filedialog.asksaveasfilename(title="Сохранить пакет как...",
                                            filetypes=[("Seed Package", "*.seedpkg"), ("JSON Files", "*.json")])
        if path:
            enc_out_entry.delete(0, "end")
            enc_out_entry.insert(0, path)

    def on_encrypt_ui() -> None:
        try:
            mnemonic = enc_mnemonic_entry.get().strip()
            if not Bip39Manager.validate(mnemonic):
                raise ValueError("Введена невалидная BIP-39 seed-фраза.")

            algo = enc_algo_var.get()
            raw_algo = algo_mapping.get(algo, algo)
            out_path = enc_out_entry.get().strip()
            if not out_path:
                raise ValueError("Укажите путь сохранения выходного файла.")

            plaintext_bytes = mnemonic.encode("utf-8")
            salt = None
            kdf_name = None
            kdf_params = None
            key = None
            kem_ciphertext = None

            if "kyber" in raw_algo or "mlkem" in raw_algo:
                if not MLKEMManager.is_supported():
                    raise ImportError("ML-KEM/Kyber не поддерживается вашей версией 'cryptography'.")
                pubkey_file = pubkey_path_entry.get().strip()
                if not pubkey_file:
                    raise ValueError("Для Kyber шифрования требуется указать файл публичного ключа.")

                with open(pubkey_file, "r", encoding="utf-8") as f:
                    pk_data = json.load(f)
                pub_bytes = base64.b64decode(pk_data["public_key"])

                kyber_algo_mapped = "mlkem" + raw_algo.replace("kyber", "").replace("mlkem", "")
                key, kem_ciphertext = MLKEMManager.encapsulate(kyber_algo_mapped, pub_bytes)
                sym_algo = "aes-256-gcm"
            else:
                sym_algo = raw_algo
                pwd = pwd_entry.get()
                if not pwd:
                    raise ValueError("Задайте пароль шифрования.")

                salt = get_random_bytes(16)
                kdf_name = "argon2id" if HAS_ARGON2 else "pbkdf2"
                if kdf_name == "argon2id":
                    kdf_params = {"memory_kib": 65536, "time_cost": 3, "parallelism": 2}
                    key = KDFManager.derive_key(pwd, salt, algorithm="argon2id", **kdf_params)
                else:
                    kdf_params = {"iterations": 200000}
                    key = KDFManager.derive_key(pwd, salt, algorithm="pbkdf2", **kdf_params)

            nonce_len = 24 if sym_algo == "xchacha20-poly1305" else 12
            nonce = get_random_bytes(nonce_len)

            aad_meta = get_metadata_aad(algo)
            aad_user = enc_aad_entry.get().encode("utf-8") if enc_aad_entry.get() else b""
            cipher_aad = aad_meta + aad_user

            ciphertext = AEADCipher.encrypt(sym_algo, key, nonce, plaintext_bytes, cipher_aad)

            container = {
                "version": "1.0.0",
                "algorithm": algo,
                "kdf": kdf_name,
                "kdf_params": kdf_params,
                "salt": base64.b64encode(salt).decode("utf-8") if salt else None,
                "nonce": base64.b64encode(nonce).decode("utf-8"),
                "aad": base64.b64encode(aad_user).decode("utf-8") if aad_user else None,
                "ciphertext": base64.b64encode(ciphertext).decode("utf-8"),
                "kem_ciphertext": base64.b64encode(kem_ciphertext).decode("utf-8") if kem_ciphertext else None,
                "created_at": datetime.datetime.now(datetime.timezone.utc).isoformat() + "Z"
            }

            container_str = json.dumps(container, indent=2)
            if enc_armor_var.get():
                container_str = armor_data(container_str)

            with open(out_path, "w", encoding="utf-8") as f:
                f.write(container_str)

            enc_status.config(text=f"[+] Пакет сохранен в {os.path.basename(out_path)}", fg=ACCENT_GREEN)
            messagebox.showinfo("Успех", f"Пакет зашифрован и успешно записан по адресу:\n{out_path}")

            # Очистка следов
            if key:
                key_mut = bytearray(key)
                clear_buffer(key_mut)
                del key, key_mut
            del plaintext_bytes
            gc.collect()

        except Exception as ex:
            messagebox.showerror("Ошибка шифрования", str(ex))

    # Компоновка формы шифрования
    frame_enc_form = tk.Frame(tab_enc, bg=BG_CARD)
    frame_enc_form.pack(fill="both", expand=True, padx=10, pady=10)

    tk.Label(frame_enc_form, text="Mnemonic Seed (BIP-39):", bg=BG_CARD, fg=TEXT_WHITE).grid(row=0, column=0,
                                                                                             sticky="e", padx=10,
                                                                                             pady=5)
    enc_mnemonic_entry = tk.Entry(frame_enc_form, bg=ENTRY_BG, fg=TEXT_WHITE, insertbackground=TEXT_WHITE,
                                  relief="flat", width=50, font=("Consolas", 10))
    enc_mnemonic_entry.grid(row=0, column=1, columnspan=2, sticky="w", padx=10, pady=5)

    tk.Label(frame_enc_form, text="Алгоритм:", bg=BG_CARD, fg=TEXT_WHITE).grid(row=1, column=0, sticky="e", padx=10,
                                                                               pady=5)
    enc_algo_combo = ttk.Combobox(frame_enc_form, textvariable=enc_algo_var,
                                  values=["aes-256-gcm", "aes-256-gcm-siv", "chacha20-poly1305", "xchacha20-poly1305",
                                          "kyber768", "kyber1024"], state="readonly", width=25)
    enc_algo_combo.grid(row=1, column=1, sticky="w", padx=10, pady=5)

    tk.Label(frame_enc_form, text="Пароль (Симм.):", bg=BG_CARD, fg=TEXT_WHITE).grid(row=2, column=0, sticky="e",
                                                                                     padx=10, pady=5)
    pwd_entry = tk.Entry(frame_enc_form, bg=ENTRY_BG, fg=TEXT_WHITE, insertbackground=TEXT_WHITE, show="*",
                         relief="flat", width=30)
    pwd_entry.grid(row=2, column=1, sticky="w", padx=10, pady=5)

    tk.Label(frame_enc_form, text="Kyber PubKey (PQ):", bg=BG_CARD, fg=TEXT_WHITE).grid(row=3, column=0, sticky="e",
                                                                                        padx=10, pady=5)
    pubkey_path_entry = tk.Entry(frame_enc_form, bg=ENTRY_BG, fg=TEXT_WHITE, insertbackground=TEXT_WHITE, relief="flat",
                                 width=40)
    pubkey_path_entry.grid(row=3, column=1, sticky="w", padx=10, pady=5)
    tk.Button(frame_enc_form, text="Обзор...", bg=ENTRY_BG, fg=TEXT_WHITE, relief="flat",
              command=select_pubkey_path).grid(row=3, column=2, sticky="w", padx=5, pady=5)

    tk.Label(frame_enc_form, text="Доп. данные (AAD):", bg=BG_CARD, fg=TEXT_WHITE).grid(row=4, column=0, sticky="e",
                                                                                        padx=10, pady=5)
    enc_aad_entry = tk.Entry(frame_enc_form, bg=ENTRY_BG, fg=TEXT_WHITE, insertbackground=TEXT_WHITE, relief="flat",
                             width=40)
    enc_aad_entry.grid(row=4, column=1, sticky="w", padx=10, pady=5)

    tk.Label(frame_enc_form, text="Выходной файл:", bg=BG_CARD, fg=TEXT_WHITE).grid(row=5, column=0, sticky="e",
                                                                                    padx=10, pady=5)
    enc_out_entry = tk.Entry(frame_enc_form, bg=ENTRY_BG, fg=TEXT_WHITE, insertbackground=TEXT_WHITE, relief="flat",
                             width=40)
    enc_out_entry.grid(row=5, column=1, sticky="w", padx=10, pady=5)
    tk.Button(frame_enc_form, text="Обзор...", bg=ENTRY_BG, fg=TEXT_WHITE, relief="flat",
              command=select_enc_out_path).grid(row=5, column=2, sticky="w", padx=5, pady=5)

    enc_armor_var = tk.BooleanVar(value=True)
    tk.Checkbutton(frame_enc_form, text="Использовать текстовую броню (Base64 Armor)", variable=enc_armor_var,
                   bg=BG_CARD, fg=TEXT_MUTED, selectcolor=BG_DARK, activebackground=BG_CARD).grid(row=6, column=1,
                                                                                                  sticky="w", padx=10,
                                                                                                  pady=5)

    tk.Button(frame_enc_form, text="ЗАШИФРОВАТЬ ПАКЕТ", bg=ENTRY_BG, fg=ACCENT_GREEN, font=("Consolas", 11, "bold"),
              relief="flat", command=on_encrypt_ui).grid(row=7, column=1, sticky="w", padx=10, pady=15)

    enc_status = tk.Label(tab_enc, text="[*] Форма шифрования готова.", bg=BG_DARK, fg=TEXT_MUTED, font=("Consolas", 9))
    enc_status.pack(fill="x", side="bottom", pady=5)

    # -----------------------------------------------------------------
    # ТАБ 4: Дешифрование
    # -----------------------------------------------------------------
    tab_dec = ttk.Frame(notebook)
    notebook.add(tab_dec, text="Дешифрование")

    dec_seed_val = ""

    def select_dec_in_path() -> None:
        path = filedialog.askopenfilename(title="Выберите зашифрованный пакет",
                                          filetypes=[("Seed Package", "*.seedpkg"), ("JSON Files", "*.json")])
        if path:
            dec_in_entry.delete(0, "end")
            dec_in_entry.insert(0, path)

    def select_privkey_path() -> None:
        path = filedialog.askopenfilename(title="Выберите приватный ключ Kyber", filetypes=[("JSON Files", "*.json")])
        if path:
            privkey_path_entry.delete(0, "end")
            privkey_path_entry.insert(0, path)

    def on_decrypt_ui() -> None:
        nonlocal dec_seed_val
        try:
            in_path = dec_in_entry.get().strip()
            if not in_path or not os.path.exists(in_path):
                raise ValueError("Укажите валидный зашифрованный пакет.")

            with open(in_path, "r", encoding="utf-8") as f:
                raw_content = f.read().strip()

            raw_content = dearmor_data(raw_content)
            container = json.loads(raw_content)

            algorithm = container["algorithm"]
            ciphertext = base64.b64decode(container["ciphertext"])
            nonce = base64.b64decode(container["nonce"])
            salt = base64.b64decode(container["salt"]) if container.get("salt") else None
            kem_ciphertext = base64.b64decode(container["kem_ciphertext"]) if container.get("kem_ciphertext") else None
            aad_user = base64.b64decode(container["aad"]) if container.get("aad") else b""
            kdf_name = container.get("kdf")
            kdf_params = container.get("kdf_params") or {}

            aad_meta = get_metadata_aad(algorithm)
            cipher_aad = aad_meta + aad_user

            raw_algo = algo_mapping.get(algorithm, algorithm)
            key = None

            if "kyber" in raw_algo or "mlkem" in raw_algo:
                privkey_file = privkey_path_entry.get().strip()
                if not privkey_file:
                    raise ValueError("Для Kyber пакета требуется приватный ключ.")
                with open(privkey_file, "r", encoding="utf-8") as f:
                    priv_data = json.load(f)
                priv_bytes = base64.b64decode(priv_data["private_key_seed"])

                kyber_algo_mapped = "mlkem" + raw_algo.replace("kyber", "").replace("mlkem", "")
                key = MLKEMManager.decapsulate(kyber_algo_mapped, priv_bytes, kem_ciphertext)
                sym_algo = "aes-256-gcm"
            else:
                sym_algo = raw_algo
                if kdf_name:
                    pwd = pwd_dec_entry.get()
                    if not pwd:
                        raise ValueError("Введите пароль дешифрования.")
                    key = KDFManager.derive_key(pwd, salt, algorithm=kdf_name, **kdf_params)  # type: ignore
                else:
                    key_hex = hex_key_entry.get().strip()
                    if not key_hex:
                        raise ValueError("Требуется HEX-ключ шифрования.")
                    key = bytes.fromhex(key_hex)

            decrypted_bytes = AEADCipher.decrypt(sym_algo, key, nonce, ciphertext, cipher_aad)
            dec_seed_val = decrypted_bytes.decode("utf-8")

            # Вывод результата в замаскированном виде
            dec_result_box.config(state="normal")
            dec_result_box.delete("1.0", "end")
            dec_result_box.insert("1.0",
                                  "• " * len(dec_seed_val.split()) if not show_dec_seed_var.get() else dec_seed_val)
            dec_result_box.config(state="disabled")

            dec_status.config(text="[+] Пакет успешно расшифрован!", fg=ACCENT_GREEN)

            if key:
                key_mut = bytearray(key)
                clear_buffer(key_mut)
                del key, key_mut
            dec_mut = bytearray(decrypted_bytes)
            clear_buffer(dec_mut)
            del decrypted_bytes, dec_mut
            gc.collect()

        except Exception as ex:
            messagebox.showerror("Ошибка дешифрования", str(ex))

    def toggle_dec_seed_visibility() -> None:
        if not dec_seed_val:
            return
        dec_result_box.config(state="normal")
        dec_result_box.delete("1.0", "end")
        dec_result_box.insert("1.0", dec_seed_val if show_dec_seed_var.get() else "• " * len(dec_seed_val.split()))
        dec_result_box.config(state="disabled")

    # Верстка дешифратора
    frame_dec_form = tk.Frame(tab_dec, bg=BG_CARD)
    frame_dec_form.pack(fill="both", expand=True, padx=10, pady=10)

    tk.Label(frame_dec_form, text="Файл пакета:", bg=BG_CARD, fg=TEXT_WHITE).grid(row=0, column=0, sticky="e", padx=10,
                                                                                  pady=5)
    dec_in_entry = tk.Entry(frame_dec_form, bg=ENTRY_BG, fg=TEXT_WHITE, insertbackground=TEXT_WHITE, relief="flat",
                            width=40)
    dec_in_entry.grid(row=0, column=1, sticky="w", padx=10, pady=5)
    tk.Button(frame_dec_form, text="Обзор...", bg=ENTRY_BG, fg=TEXT_WHITE, relief="flat",
              command=select_dec_in_path).grid(row=0, column=2, sticky="w", padx=5, pady=5)

    tk.Label(frame_dec_form, text="Пароль дешифратора:", bg=BG_CARD, fg=TEXT_WHITE).grid(row=1, column=0, sticky="e",
                                                                                         padx=10, pady=5)
    pwd_dec_entry = tk.Entry(frame_dec_form, bg=ENTRY_BG, fg=TEXT_WHITE, insertbackground=TEXT_WHITE, show="*",
                             relief="flat", width=30)
    pwd_dec_entry.grid(row=1, column=1, sticky="w", padx=10, pady=5)

    tk.Label(frame_dec_form, text="HEX-ключ (если без pwd):", bg=BG_CARD, fg=TEXT_WHITE).grid(row=2, column=0,
                                                                                              sticky="e", padx=10,
                                                                                              pady=5)
    hex_key_entry = tk.Entry(frame_dec_form, bg=ENTRY_BG, fg=TEXT_WHITE, insertbackground=TEXT_WHITE, relief="flat",
                             width=40)
    hex_key_entry.grid(row=2, column=1, sticky="w", padx=10, pady=5)

    tk.Label(frame_dec_form, text="Kyber PrivKey (PQ):", bg=BG_CARD, fg=TEXT_WHITE).grid(row=3, column=0, sticky="e",
                                                                                         padx=10, pady=5)
    privkey_path_entry = tk.Entry(frame_dec_form, bg=ENTRY_BG, fg=TEXT_WHITE, insertbackground=TEXT_WHITE,
                                  relief="flat", width=40)
    privkey_path_entry.grid(row=3, column=1, sticky="w", padx=10, pady=5)
    tk.Button(frame_dec_form, text="Обзор...", bg=ENTRY_BG, fg=TEXT_WHITE, relief="flat",
              command=select_privkey_path).grid(row=3, column=2, sticky="w", padx=5, pady=5)

    tk.Button(frame_dec_form, text="РАСШИФРОВАТЬ СЕКРЕТ", bg=ENTRY_BG, fg=ACCENT_GREEN, font=("Consolas", 11, "bold"),
              relief="flat", command=on_decrypt_ui).grid(row=4, column=1, sticky="w", padx=10, pady=15)

    dec_result_box = tk.Text(frame_dec_form, height=3, bg=ENTRY_BG, fg=TEXT_WHITE, insertbackground=TEXT_WHITE,
                             state="disabled", font=("Consolas", 11), relief="flat")
    dec_result_box.grid(row=5, column=0, columnspan=3, padx=10, pady=10, sticky="nsew")
    frame_dec_form.grid_rowconfigure(5, weight=1)

    show_dec_seed_var = tk.BooleanVar(value=False)
    tk.Checkbutton(frame_dec_form, text="Показать seed-фразу", variable=show_dec_seed_var, bg=BG_CARD, fg=TEXT_MUTED,
                   selectcolor=BG_DARK, activebackground=BG_CARD, command=toggle_dec_seed_visibility).grid(row=6,
                                                                                                           column=0,
                                                                                                           sticky="w",
                                                                                                           padx=10,
                                                                                                           pady=5)

    tk.Button(frame_dec_form, text="Скопировать фразу", bg=ENTRY_BG, fg=TEXT_WHITE, relief="flat",
              command=lambda: secure_copy(dec_seed_val, dec_status) if dec_seed_val else None).grid(row=6, column=1,
                                                                                                    sticky="e", padx=10,
                                                                                                    pady=5)

    dec_status = tk.Label(tab_dec, text="[*] Ожидание дешифрования.", bg=BG_DARK, fg=TEXT_MUTED, font=("Consolas", 9))
    dec_status.pack(fill="x", side="bottom", pady=5)

    # -----------------------------------------------------------------
    # ТАБ 5: Постквантовые Ключи (ML-KEM)
    # -----------------------------------------------------------------
    tab_keys = ttk.Frame(notebook)
    notebook.add(tab_keys, text="PQ Ключи")

    pq_algo_var = tk.StringVar(value="kyber768")

    def select_keygen_prefix() -> None:
        path = filedialog.asksaveasfilename(title="Укажите префикс сохранения ключей...")
        if path:
            keygen_prefix_entry.delete(0, "end")
            keygen_prefix_entry.insert(0, path)

    def on_generate_pq_keys() -> None:
        try:
            if not MLKEMManager.is_supported():
                raise ImportError("ML-KEM/Kyber не поддерживается текущей версией библиотеки 'cryptography'.")

            algo = pq_algo_var.get()
            prefix = keygen_prefix_entry.get().strip()
            if not prefix:
                raise ValueError("Укажите базовый префикс пути сохранения ключей.")

            kyber_algo_mapped = "mlkem" + algo.replace("kyber", "").replace("mlkem", "")
            priv_bytes, pub_bytes = MLKEMManager.generate_keypair(kyber_algo_mapped)

            priv_key_data = {
                "version": "1.0.0",
                "algorithm": algo,
                "created_at": datetime.datetime.now(datetime.timezone.utc).isoformat() + "Z",
                "private_key_seed": base64.b64encode(priv_bytes).decode("utf-8")
            }
            pub_key_data = {
                "version": "1.0.0",
                "algorithm": algo,
                "created_at": datetime.datetime.now(datetime.timezone.utc).isoformat() + "Z",
                "public_key": base64.b64encode(pub_bytes).decode("utf-8")
            }

            priv_file = f"{prefix}_priv.json"
            pub_file = f"{prefix}_pub.json"

            with open(priv_file, "w", encoding="utf-8") as f:
                json.dump(priv_key_data, f, indent=2)
            with open(pub_file, "w", encoding="utf-8") as f:
                json.dump(pub_key_data, f, indent=2)

            keys_status.config(text=f"[+] Ключи сохранены: {os.path.basename(prefix)}", fg=ACCENT_GREEN)
            messagebox.showinfo("Успех",
                                f"Ключевая пара успешно сгенерирована!\nПриватный: {priv_file}\nПубличный: {pub_file}")

        except Exception as ex:
            messagebox.showerror("Ошибка генерации", str(ex))

    # Верстка генератора ключей
    frame_keys_form = tk.Frame(tab_keys, bg=BG_CARD)
    frame_keys_form.pack(fill="both", expand=True, padx=10, pady=10)

    tk.Label(frame_keys_form, text="Решеточный алгоритм ML-KEM (Kyber):", bg=BG_CARD, fg=TEXT_WHITE).pack(anchor="w",
                                                                                                          padx=15,
                                                                                                          pady=5)
    pq_combo = ttk.Combobox(frame_keys_form, textvariable=pq_algo_var, values=["kyber768", "kyber1024"],
                            state="readonly", width=20)
    pq_combo.pack(anchor="w", padx=15, pady=5)

    tk.Label(frame_keys_form, text="Базовое имя файлов ключей (Префикс):", bg=BG_CARD, fg=TEXT_WHITE).pack(anchor="w",
                                                                                                           padx=15,
                                                                                                           pady=5)

    frame_prefix_row = tk.Frame(frame_keys_form, bg=BG_CARD)
    frame_prefix_row.pack(fill="x", padx=15, pady=5)
    keygen_prefix_entry = tk.Entry(frame_prefix_row, bg=ENTRY_BG, fg=TEXT_WHITE, insertbackground=TEXT_WHITE,
                                   relief="flat", width=45)
    keygen_prefix_entry.pack(side="left")
    tk.Button(frame_prefix_row, text="Обзор...", bg=ENTRY_BG, fg=TEXT_WHITE, relief="flat",
              command=select_keygen_prefix).pack(side="left", padx=5)

    tk.Button(frame_keys_form, text="СГЕНЕРИРОВАТЬ КЛЮЧИ", bg=ENTRY_BG, fg=ACCENT_GREEN, font=("Consolas", 11, "bold"),
              relief="flat", command=on_generate_pq_keys).pack(anchor="w", padx=15, pady=20)

    keys_status = tk.Label(tab_keys, text="[*] Генератор ключей готов.", bg=BG_DARK, fg=TEXT_MUTED,
                           font=("Consolas", 9))
    keys_status.pack(fill="x", side="bottom", pady=5)

    # Запуск
    root.mainloop()


# Mapping
algo_mapping = {
    "kyber": "kyber768",
    "kyber768": "kyber768",
    "kyber1024": "kyber1024",
    "aes-gcm": "aes-256-gcm",
    "aes-256-gcm": "aes-256-gcm",
    "aes-256-gcm-siv": "aes-256-gcm-siv",
    "chacha20-poly1305": "chacha20-poly1305",
    "xchacha20": "xchacha20-poly1305",
    "xchacha20-poly1305": "xchacha20-poly1305"
}


# =====================================================================
# Главный распределитель CLI
# =====================================================================

def main() -> None:
    parser = argparse.ArgumentParser(
        description="SeedVault: Инструмент для холодного шифрования BIP-39 seed-фраз."
    )
    subparsers = parser.add_subparsers(dest="command", required=True)

    # SUBCOMMAND: gui
    subparsers.add_parser("gui", help="Запустить защищенный графический интерфейс (GUI)")

    # SUBCOMMAND: generate
    gen_p = subparsers.add_parser("generate", help="Сгенерировать случайную BIP-39 seed-фразу")
    gen_p.add_argument("--seed-length", type=int, choices=[12, 18, 24], default=24, help="Число слов")

    # SUBCOMMAND: import
    subparsers.add_parser("import", help="Проверить валидность существующей seed-фразы")

    # SUBCOMMAND: split
    split_p = subparsers.add_parser("split", help="Разделить фразу методом Шамира (SSS)")
    split_p.add_argument("--in", dest="infile", type=str, help="Путь к файлу с seed-фразой")
    split_p.add_argument("--n", type=int, required=True, help="Общее число генерируемых долей")
    split_p.add_argument("--k", type=int, required=True, help="Пороговое число долей для восстановления")
    split_p.add_argument("--out", type=str, help="Папка для сохранения файлов долей секрета")
    split_p.add_argument("--mnemonic-shares", action="store_true", help="Сохранить доли секрета как BIP-39 слова")

    # SUBCOMMAND: combine
    comb_p = subparsers.add_parser("combine", help="Собрать доли секрета воедино")
    comb_p.add_argument("--in", dest="infile", type=str, help="Путь к папке с файлами долей (share_*.txt)")
    comb_p.add_argument("--out", type=str, help="Файл для записи восстановленного seed")

    # SUBCOMMAND: encrypt
    enc_p = subparsers.add_parser("encrypt", help="Зашифровать seed-фразу в пакет-контейнер")
    enc_p.add_argument("--algo", type=str, choices=list(algo_mapping.keys()), default="aes-256-gcm",
                       help="Алгоритм шифрования")
    enc_p.add_argument("--kdf", type=str, choices=["argon2id", "pbkdf2"], default="argon2id",
                       help="Функция деривации пароля")
    enc_p.add_argument("--password", action="store_true", help="Запросить пароль через терминал")
    enc_p.add_argument("--pubkey", type=str, help="Путь к файлу публичного ключа Kyber/ML-KEM")
    enc_p.add_argument("--in", dest="infile", type=str, help="Путь к файлу с исходным seed")
    enc_p.add_argument("--out", type=str, help="Выходной файл")
    enc_p.add_argument("--aad", type=str, help="Строка дополнительных данных (AAD) пользователя")
    enc_p.add_argument("--armor", action="store_true", help="Включить Base64 бронирование JSON")
    enc_p.add_argument("--force", action="store_true", help="Перезаписывать существующие файлы")

    # SUBCOMMAND: decrypt
    dec_p = subparsers.add_parser("decrypt", help="Расшифровать пакет-контейнер")
    dec_p.add_argument("--in", dest="infile", type=str, required=True, help="Входной файл пакета")
    dec_p.add_argument("--out", type=str, help="Путь для вывода расшифрованного seed (иначе в консоль)")
    dec_p.add_argument("--privkey", type=str, help="Путь к файлу приватного ключа Kyber/ML-KEM")
    dec_p.add_argument("--password", action="store_true", help="Принудительный запрос пароля")

    # SUBCOMMAND: keygen
    key_p = subparsers.add_parser("keygen", help="Генерация ключевой пары Kyber/ML-KEM")
    key_p.add_argument("--algo", type=str, choices=["kyber768", "kyber1024"], default="kyber768",
                       help="Уровень криптостойкости")
    key_p.add_argument("--out", type=str, required=True, help="Базовое имя файлов ключей (напр. keys/mykey)")

    # SUBCOMMAND: info
    info_p = subparsers.add_parser("info", help="Прочитать метаданные зашифрованного пакета")
    info_p.add_argument("--in", dest="infile", type=str, required=True, help="Путь к файлу пакета")

    args = parser.parse_args()

    try:
        # -------------------------------------------------------------
        # 0. GUI LAUNCH
        # -------------------------------------------------------------
        if args.command == "gui":
            launch_gui()

        # -------------------------------------------------------------
        # 1. GENERATE
        # -------------------------------------------------------------
        elif args.command == "generate":
            mnemonic = Bip39Manager.generate(args.seed_length)
            print(mnemonic)
            mnemonic_mut = bytearray(mnemonic.encode("utf-8"))
            clear_buffer(mnemonic_mut)
            del mnemonic, mnemonic_mut
            gc.collect()

        # -------------------------------------------------------------
        # 2. IMPORT (VALIDATE)
        # -------------------------------------------------------------
        elif args.command == "import":
            mnemonic = input("Введите BIP-39 seed-фразу для верификации: ").strip()
            if Bip39Manager.validate(mnemonic):
                print("[+] Успех: Seed-фраза валидна (корректные слова и контрольная сумма).")
            else:
                print("[-] Ошибка: Фраза не прошла проверку BIP-39.", file=sys.stderr)
                sys.exit(1)
            mnemonic_mut = bytearray(mnemonic.encode("utf-8"))
            clear_buffer(mnemonic_mut)
            del mnemonic, mnemonic_mut
            gc.collect()

        # -------------------------------------------------------------
        # 3. SPLIT
        # -------------------------------------------------------------
        elif args.command == "split":
            if args.infile:
                with open(args.infile, "r", encoding="utf-8") as f:
                    mnemonic = f.read().strip()
            else:
                mnemonic = input("Введите фразу для разделения секрета Шамира: ").strip()

            if not Bip39Manager.validate(mnemonic):
                print("[-] Ошибка: Введенная фраза не является валидной BIP-39.", file=sys.stderr)
                sys.exit(1)

            entropy = Bip39Manager.mnemonic_to_entropy(mnemonic)
            shares = ShamirSecretSharing.split(entropy, args.n, args.k)

            formatted_shares = []
            for x, s_bytes in shares:
                share_str = encode_share(x, s_bytes, format_mnemonic=args.mnemonic_shares)
                formatted_shares.append((x, share_str))

            if args.out:
                os.makedirs(args.out, exist_ok=True)
                for x, share_str in formatted_shares:
                    file_path = os.path.join(args.out, f"share_{x:02x}.txt")
                    with open(file_path, "w", encoding="utf-8") as f:
                        f.write(share_str)
                print(
                    f"[+] Сгенерировано долей: {args.n}. Порог восстановления k={args.k}. Сохранено в папку: '{args.out}'")
            else:
                for _, share_str in formatted_shares:
                    print(share_str)

            entropy_mut = bytearray(entropy)
            clear_buffer(entropy_mut)
            del entropy, entropy_mut
            gc.collect()

        # -------------------------------------------------------------
        # 4. COMBINE
        # -------------------------------------------------------------
        elif args.command == "combine":
            share_strings = []
            if args.infile:
                if not os.path.isdir(args.infile):
                    print(f"[-] Ошибка: Каталог '{args.infile}' не найден.", file=sys.stderr)
                    sys.exit(1)
                for fname in os.listdir(args.infile):
                    fpath = os.path.join(args.infile, fname)
                    if os.path.isfile(fpath) and fname.endswith(".txt"):
                        with open(fpath, "r", encoding="utf-8") as f:
                            share_strings.append(f.read().strip())
            else:
                print("Введите секретные доли (по одной на строку, для окончания ввода нажмите Enter):")
                while True:
                    line = input().strip()
                    if not line:
                        break
                    share_strings.append(line)

            if not share_strings:
                print("[-] Ошибка: Доли не предоставлены.", file=sys.stderr)
                sys.exit(1)

            parsed_shares = []
            for item in share_strings:
                try:
                    parsed_shares.append(decode_share(item))
                except Exception as e:
                    print(f"[-] Ошибка разбора доли: {e}", file=sys.stderr)
                    sys.exit(1)

            try:
                entropy = ShamirSecretSharing.combine(parsed_shares)
                reconstructed_mnemonic = Bip39Manager.entropy_to_mnemonic(entropy)

                if args.out:
                    with open(args.out, "w", encoding="utf-8") as f:
                        f.write(reconstructed_mnemonic)
                    print(f"[+] Секрет успешно восстановлен и записан в '{args.out}'")
                else:
                    print("\n[+] Восстановленный секрет:")
                    print(reconstructed_mnemonic)

                entropy_mut = bytearray(entropy)
                clear_buffer(entropy_mut)
                del entropy, entropy_mut
            except Exception as e:
                print(f"[-] Ошибка восстановления секрета: {e}", file=sys.stderr)
                sys.exit(1)

        # -------------------------------------------------------------
        # 5. ENCRYPT
        # -------------------------------------------------------------
        elif args.command == "encrypt":
            if args.out and os.path.exists(args.out) and not args.force:
                print(f"[-] Ошибка: Файл '{args.out}' уже существует. Укажите --force для перезаписи.", file=sys.stderr)
                sys.exit(1)

            if args.infile:
                with open(args.infile, "r", encoding="utf-8") as f:
                    mnemonic = f.read().strip()
            else:
                mnemonic = input("Введите seed-фразу для шифрования: ").strip()

            if not Bip39Manager.validate(mnemonic):
                print("[-] Ошибка: Фраза не прошла валидацию BIP-39.", file=sys.stderr)
                sys.exit(1)

            plaintext_bytes = mnemonic.encode("utf-8")
            raw_algo = algo_mapping[args.algo]

            salt = None
            kdf_name = None
            kdf_params = None
            key = None
            kem_ciphertext = None

            if "kyber" in raw_algo or "mlkem" in raw_algo:
                if not MLKEMManager.is_supported():
                    print("[-] Ошибка: ML-KEM/Kyber не поддерживается текущей версией библиотеки 'cryptography'.",
                          file=sys.stderr)
                    sys.exit(1)
                if not args.pubkey:
                    print("[-] Ошибка: Публичный ключ получателя (--pubkey) обязателен для ML-KEM.", file=sys.stderr)
                    sys.exit(1)

                with open(args.pubkey, "r", encoding="utf-8") as f:
                    pk_data = json.load(f)
                pub_bytes = base64.b64decode(pk_data["public_key"])

                kyber_algo_mapped = "mlkem" + raw_algo.replace("kyber", "").replace("mlkem", "")
                key, kem_ciphertext = MLKEMManager.encapsulate(kyber_algo_mapped, pub_bytes)
                sym_algo = "aes-256-gcm"
            else:
                sym_algo = raw_algo
                if args.password:
                    import getpass
                    pwd = getpass.getpass("Введите пароль для шифрования пакета: ")
                    pwd_confirm = getpass.getpass("Подтвердите пароль: ")
                    if pwd != pwd_confirm:
                        print("[-] Ошибка: Пароли не совпадают.", file=sys.stderr)
                        sys.exit(1)

                    salt = get_random_bytes(16)
                    kdf_name = args.kdf
                    if kdf_name == "argon2id":
                        kdf_params = {"memory_kib": 65536, "time_cost": 3, "parallelism": 2}
                        key = KDFManager.derive_key(pwd, salt, algorithm="argon2id", **kdf_params)
                    else:
                        kdf_params = {"iterations": 200000}
                        key = KDFManager.derive_key(pwd, salt, algorithm="pbkdf2", **kdf_params)
                else:
                    key = get_random_bytes(32)
                    print("\n[!] ВНИМАНИЕ: Пароль не задан. Сгенерирован безопасный случайный ключ дешифрования.")
                    print(f"Ключ расшифровки (Hex): {key.hex()}")
                    print("ОБЯЗАТЕЛЬНО сохраните данный ключ в надежном месте.\n")

            nonce_len = 24 if sym_algo == "xchacha20-poly1305" else 12
            nonce = get_random_bytes(nonce_len)

            aad_meta = get_metadata_aad(args.algo)
            aad_user = args.aad.encode("utf-8") if args.aad else b""
            cipher_aad = aad_meta + aad_user

            ciphertext = AEADCipher.encrypt(sym_algo, key, nonce, plaintext_bytes, cipher_aad)

            container = {
                "version": "1.0.0",
                "algorithm": args.algo,
                "kdf": kdf_name,
                "kdf_params": kdf_params,
                "salt": base64.b64encode(salt).decode("utf-8") if salt else None,
                "nonce": base64.b64encode(nonce).decode("utf-8"),
                "aad": base64.b64encode(args.aad.encode("utf-8")).decode("utf-8") if args.aad else None,
                "ciphertext": base64.b64encode(ciphertext).decode("utf-8"),
                "kem_ciphertext": base64.b64encode(kem_ciphertext).decode("utf-8") if kem_ciphertext else None,
                "created_at": datetime.datetime.now(datetime.timezone.utc).isoformat() + "Z"
            }

            container_str = json.dumps(container, indent=2)
            if args.armor:
                container_str = armor_data(container_str)

            if args.out:
                with open(args.out, "w", encoding="utf-8") as f:
                    f.write(container_str)
                print(f"[+] Зашифрованный пакет успешно сохранен в '{args.out}'.")
            else:
                print(container_str)

            if key:
                key_mut = bytearray(key)
                clear_buffer(key_mut)
                del key, key_mut
            del plaintext_bytes
            gc.collect()

        # -------------------------------------------------------------
        # 6. DECRYPT
        # -------------------------------------------------------------
        elif args.command == "decrypt":
            with open(args.infile, "r", encoding="utf-8") as f:
                raw_content = f.read().strip()

            try:
                raw_content = dearmor_data(raw_content)
                container = json.loads(raw_content)
            except Exception as e:
                print(f"[-] Ошибка: Файл пакета имеет неверный формат или поврежден ({e}).", file=sys.stderr)
                sys.exit(1)

            algorithm = container["algorithm"]
            ciphertext = base64.b64decode(container["ciphertext"])
            nonce = base64.b64decode(container["nonce"])
            salt = base64.b64decode(container["salt"]) if container.get("salt") else None
            kem_ciphertext = base64.b64decode(container["kem_ciphertext"]) if container.get("kem_ciphertext") else None
            aad_user = base64.b64decode(container["aad"]) if container.get("aad") else b""
            kdf_name = container.get("kdf")
            kdf_params = container.get("kdf_params") or {}

            aad_meta = get_metadata_aad(algorithm)
            cipher_aad = aad_meta + aad_user

            raw_algo = algo_mapping[algorithm]
            key = None

            if "kyber" in raw_algo or "mlkem" in raw_algo:
                if not args.privkey:
                    print("[-] Ошибка: Для ML-KEM пакетов необходим приватный ключ получателя (--privkey).",
                          file=sys.stderr)
                    sys.exit(1)
                with open(args.privkey, "r", encoding="utf-8") as f:
                    priv_data = json.load(f)
                priv_bytes = base64.b64decode(priv_data["private_key_seed"])

                kyber_algo_mapped = "mlkem" + raw_algo.replace("kyber", "").replace("mlkem", "")
                key = MLKEMManager.decapsulate(kyber_algo_mapped, priv_bytes, kem_ciphertext)
                sym_algo = "aes-256-gcm"
            else:
                sym_algo = raw_algo
                if kdf_name:
                    import getpass
                    pwd = getpass.getpass("Введите пароль для расшифрования пакета: ")
                    key = KDFManager.derive_key(
                        password=pwd,
                        salt=salt,  # type: ignore
                        algorithm=kdf_name,
                        **kdf_params
                    )
                else:
                    key_hex = input("Введите HEX-ключ шифрования (32 байта): ").strip()
                    try:
                        key = bytes.fromhex(key_hex)
                    except ValueError:
                        print("[-] Ошибка: Ключ должен быть представлен HEX-строкой.", file=sys.stderr)
                        sys.exit(1)

            try:
                decrypted_bytes = AEADCipher.decrypt(sym_algo, key, nonce, ciphertext, cipher_aad)
                decrypted_str = decrypted_bytes.decode("utf-8")

                if args.out:
                    with open(args.out, "w", encoding="utf-8") as f:
                        f.write(decrypted_str)
                    print(f"[+] Seed успешно расшифрован и сохранен в '{args.out}'.")
                else:
                    print("\n[+] Расшифрованная seed-фраза:")
                    print(decrypted_str)

                dec_mut = bytearray(decrypted_bytes)
                clear_buffer(dec_mut)
                del decrypted_bytes, dec_mut
            except Exception as e:
                print(f"[-] Расшифрование не удалось: {e}", file=sys.stderr)
                sys.exit(1)
            finally:
                if key:
                    key_mut = bytearray(key)
                    clear_buffer(key_mut)
                    del key, key_mut
                gc.collect()

        # -------------------------------------------------------------
        # 7. KEYGEN
        # -------------------------------------------------------------
        elif args.command == "keygen":
            if not MLKEMManager.is_supported():
                print("[-] Ошибка: ML-KEM/Kyber не поддерживается текущей версией библиотеки 'cryptography'.",
                      file=sys.stderr)
                sys.exit(1)

            algorithm = args.algo.lower()
            kyber_algo_mapped = "mlkem" + algorithm.replace("kyber", "").replace("mlkem", "")

            print(f"[*] Генерация пары ключей для {algorithm.upper()}...")
            priv_bytes, pub_bytes = MLKEMManager.generate_keypair(kyber_algo_mapped)

            priv_key_data = {
                "version": "1.0.0",
                "algorithm": algorithm,
                "created_at": datetime.datetime.now(datetime.timezone.utc).isoformat() + "Z",
                "private_key_seed": base64.b64encode(priv_bytes).decode("utf-8")
            }
            pub_key_data = {
                "version": "1.0.0",
                "algorithm": algorithm,
                "created_at": datetime.datetime.now(datetime.timezone.utc).isoformat() + "Z",
                "public_key": base64.b64encode(pub_bytes).decode("utf-8")
            }

            priv_file = f"{args.out}_priv.json"
            pub_file = f"{args.out}_pub.json"

            with open(priv_file, "w", encoding="utf-8") as f:
                json.dump(priv_key_data, f, indent=2)
            with open(pub_file, "w", encoding="utf-8") as f:
                json.dump(pub_key_data, f, indent=2)

            print(f"[+] Приватный ключ сохранен в: {priv_file}")
            print(f"[+] Публичный ключ сохранен в: {pub_file}")

        # -------------------------------------------------------------
        # 8. INFO
        # -------------------------------------------------------------
        elif args.command == "info":
            with open(args.infile, "r", encoding="utf-8") as f:
                raw_content = f.read().strip()

            raw_content = dearmor_data(raw_content)
            container = json.loads(raw_content)

            print("\n=== МЕТАДАННЫЕ ПАКЕТА ===")
            print(f"Версия структуры:    {container.get('version')}")
            print(f"Выбранный алгоритм:  {container.get('algorithm')}")
            print(f"Параметры KDF:       {container.get('kdf', 'Нет (Случайный ключ / Kyber)')}")
            if container.get("kdf_params"):
                print(f"Параметры KDF:       {container.get('kdf_params')}")
            print(f"Использует соль:     {'Да' if container.get('salt') else 'Нет'}")
            print(f"Использует nonce:    {'Да' if container.get('nonce') else 'Нет'}")
            print(f"Пользовательские AAD:{'Да' if container.get('aad') else 'Нет'}")
            print(f"Использует КЕМ:      {'Да' if container.get('kem_ciphertext') else 'Нет'}")
            print(f"Время создания:      {container.get('created_at')}")
            print("=========================\n")

    except KeyboardInterrupt:
        print("\n[!] Операция прервана пользователем.", file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    main()
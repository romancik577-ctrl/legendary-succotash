"""
seed_checker.py

Скрипт генерирует BIP-39 seed-фразы из 24 слов, деривирует адреса кошельков Bitcoin и Ethereum,
и проверяет их баланс. Поддерживает работу через графический интерфейс (GUI) или командную строку (CLI).
ВНИМАНИЕ: Скрипт разработан исключительно в образовательных целях. Автор не несет ответственности за использование
данного скрипта в нелегальных целях или за любой иной причиненный ущерб.
"""

import os
import sys
import time
import json
import hmac
import hashlib
import requests
import datetime
from typing import Optional

# Пытаемся импортировать библиотеку mnemonic с флагом ее доступности
try:
    from mnemonic import Mnemonic
    HAS_MNEMONIC = True
except ImportError:
    HAS_MNEMONIC = False

# Источник случайных байтов
_random_bytes_source = os.urandom


def get_random_bytes(n: int) -> bytes:
    """Генерация n случайных байтов через os.urandom."""
    return _random_bytes_source(n)


class Bip39Manager:
    """Класс для генерации, валидации и деривации seed-фраз BIP-39."""

    @staticmethod
    def _get_mnemo(language: str) -> "Mnemonic":
        """Инициализация библиотеки mnemonic для выбранного языка."""
        import unicodedata
        if not HAS_MNEMONIC:
            raise ImportError("Требуется библиотека 'mnemonic'. Установите: pip install mnemonic")
        mnemo = Mnemonic(language)
        mnemo.wordlist = [unicodedata.normalize("NFKD", w) for w in mnemo.wordlist]
        return mnemo

    @staticmethod
    def generate(words_count: int = 24, language: str = "english") -> str:
        """Генерация случайной seed-фразы BIP-39 заданной длины."""
        strength_map = {12: 128, 18: 192, 24: 256}
        if words_count not in strength_map:
            raise ValueError("Допускается только длина в 12, 18 или 24 слова.")
        try:
            mnemo = Bip39Manager._get_mnemo(language)
        except Exception as e:
            raise ValueError(f"Неподдерживаемый язык BIP-39: {language}") from e
        return mnemo.generate(strength=strength_map[words_count])

    @staticmethod
    def validate(mnemonic_str: str, language: Optional[str] = None) -> bool:
        """Валидация BIP-39 фразы на корректность чексуммы."""
        if not HAS_MNEMONIC:
            raise ImportError("Требуется библиотека 'mnemonic'. Установите: pip install mnemonic")
        clean_words = " ".join(mnemonic_str.strip().split())
        if language:
            try:
                mnemo = Bip39Manager._get_mnemo(language)
                return mnemo.check(clean_words)
            except Exception:
                return False
        # Автоопределение языка
        for lang in Mnemonic.list_languages():
            try:
                mnemo = Bip39Manager._get_mnemo(lang)
                if mnemo.check(clean_words):
                    return True
            except Exception:
                continue
        return False

    @staticmethod
    def derive_seed(mnemonic_str: str, passphrase: str = "") -> bytes:
        """Деривация 512-битного seed из BIP-39 фразы."""
        try:
            mnemo = Bip39Manager._get_mnemo("english")
        except Exception as e:
            raise ValueError("Не удалось инициализировать Mnemonic бэкенд.") from e
        clean_words = " ".join(mnemonic_str.strip().split())
        return mnemo.to_seed(clean_words, passphrase=passphrase)


# =====================================================================
# Вспомогательные математические функции secp256k1 и BIP32 (для fallback)
# =====================================================================

N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
P = 2**256 - 2**32 - 977
Gx = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
Gy = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (Gx, Gy)


def _double_point(point: tuple[int, int]) -> tuple[int, int]:
    """Удвоение точки на эллиптической кривой secp256k1."""
    x, y = point
    if y == 0:
        return (0, 0)
    slope = (3 * x * x) * pow(2 * y, P - 2, P) % P
    nx = (slope * slope - 2 * x) % P
    ny = (slope * (x - nx) - y) % P
    return (nx, ny)


def _add_points(p1: tuple[int, int], p2: tuple[int, int]) -> tuple[int, int]:
    """Сложение двух точек на эллиптической кривой secp256k1."""
    if p1 == (0, 0):
        return p2
    if p2 == (0, 0):
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if y1 == y2:
            return _double_point(p1)
        else:
            return (0, 0)
    slope = (y2 - y1) * pow(x2 - x1, P - 2, P) % P
    nx = (slope * slope - x1 - x2) % P
    ny = (slope * (x1 - nx) - y1) % P
    return (nx, ny)


def _multiply_point(scalar: int, point: tuple[int, int] = G) -> tuple[int, int]:
    """Умножение точки эллиптической кривой на скаляр."""
    scalar = scalar % N
    result = (0, 0)
    base = point
    while scalar > 0:
        if scalar & 1:
            result = _add_points(result, base)
        base = _double_point(base)
        scalar >>= 1
    return result


def _get_compressed_pubkey(private_key_bytes: bytes) -> bytes:
    """Получение сжатого публичного ключа из приватного ключа."""
    scalar = int.from_bytes(private_key_bytes, "big")
    x, y = _multiply_point(scalar)
    prefix = b"\x02" if y % 2 == 0 else b"\x03"
    return prefix + x.to_bytes(32, "big")


def _bip32_ckd_priv(k_par: bytes, c_par: bytes, i: int) -> tuple[bytes, bytes]:
    """Деривация дочернего приватного ключа (BIP32 Child Key Derivation)."""
    i_bytes = i.to_bytes(4, "big")
    if i >= 0x80000000:
        data = b"\x00" + k_par + i_bytes
    else:
        data = _get_compressed_pubkey(k_par) + i_bytes
    I = hmac.new(c_par, data, hashlib.sha512).digest()
    I_L, I_R = I[:32], I[32:]

    k_par_int = int.from_bytes(k_par, "big")
    I_L_int = int.from_bytes(I_L, "big")
    k_i_int = (I_L_int + k_par_int) % N
    k_i = k_i_int.to_bytes(32, "big")
    return k_i, I_R


def _derive_path(seed_bytes: bytes, path: str) -> bytes:
    """Деривация приватного ключа по указанному пути деривации (например, m/44'/0'/0'/0/0)."""
    I = hmac.new(b"Bitcoin seed", seed_bytes, hashlib.sha512).digest()
    k, c = I[:32], I[32:]
    parts = path.split("/")
    for part in parts[1:]:
        if part.endswith("'"):
            index = int(part[:-1]) + 0x80000000
        else:
            index = int(part)
        k, c = _bip32_ckd_priv(k, c, index)
    return k


_ALPHABET = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"


def _base58_encode(b: bytes) -> str:
    """Кодирование в Base58 с учетом ведущих нулей."""
    n = int.from_bytes(b, "big")
    res = []
    while n > 0:
        n, r = divmod(n, 58)
        res.append(_ALPHABET[r])
    pad = 0
    for byte in b:
        if byte == 0:
            pad += 1
        else:
            break
    return "1" * pad + "".join(reversed(res))


def _private_key_to_wif(private_key_bytes: bytes) -> str:
    """Конвертация сырого приватного ключа в формат WIF (для библиотеки bit)."""
    extended = b"\x80" + private_key_bytes + b"\x01"
    checksum = hashlib.sha256(hashlib.sha256(extended).digest()).digest()[:4]
    return _base58_encode(extended + checksum)


# =====================================================================
# Собственная чистая Python реализация Keccak-256 (EIP-55 и Ethereum)
# =====================================================================

RC = [
    0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
    0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
    0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008
]

r_rot = [
    [0,  36,  3, 41, 18],
    [1,  44, 10, 45,  2],
    [62,  6, 43, 15, 61],
    [28, 55, 25, 21, 56],
    [27, 20, 39,  8, 14]
]


def _keccak_f1600(state: list[int]) -> list[int]:
    """Спунж-функция перестановки Keccak-f[1600]."""
    for round_idx in range(24):
        # Theta
        C = [state[x] ^ state[x+5] ^ state[x+10] ^ state[x+15] ^ state[x+20] for x in range(5)]
        D = [C[(x-1)%5] ^ (((C[(x+1)%5] << 1) | (C[(x+1)%5] >> 63)) & 0xFFFFFFFFFFFFFFFF) for x in range(5)]
        state = [state[i] ^ D[i%5] for i in range(25)]
        
        # Rho and Pi
        next_state = [0] * 25
        for x in range(5):
            for y in range(5):
                val = state[x + 5*y]
                rot = r_rot[x][y]
                rotated = (((val << rot) | (val >> (64-rot))) & 0xFFFFFFFFFFFFFFFF) if rot > 0 else val
                next_state[y + 5*((2*x + 3*y)%5)] = rotated
        state = next_state
        
        # Chi
        next_state = [0] * 25
        for y in range(5):
            for x in range(5):
                next_state[x + 5*y] = state[x + 5*y] ^ ((~state[(x+1)%5 + 5*y]) & state[(x+2)%5 + 5*y])
        state = next_state
        
        # Iota
        state[0] ^= RC[round_idx]
        
    return state


def keccak_256(data: bytes) -> bytes:
    """Вычисление хэша Keccak-256 в чистом Python."""
    rate = 136
    padded = bytearray(data)
    padded.append(0x01)
    while len(padded) % rate != rate - 1:
        padded.append(0x00)
    padded.append(0x80)
    
    state = [0] * 25
    for block_idx in range(0, len(padded), rate):
        block = padded[block_idx:block_idx+rate]
        for i in range(rate // 8):
            word = int.from_bytes(block[i*8:i*8+8], 'little')
            state[i] ^= word
        state = _keccak_f1600(state)
        
    out = bytearray()
    for i in range(4):
        out.extend(state[i].to_bytes(8, 'little'))
    return bytes(out)


def to_checksum_address(address_hex: str) -> str:
    """Конвертация адреса Ethereum в стандарт EIP-55 с контрольной суммой регистра."""
    addr = address_hex.lower().replace("0x", "")
    h = keccak_256(addr.encode("ascii")).hex()
    checksum_addr = []
    for i, char in enumerate(addr):
        if char in "0123456789":
            checksum_addr.append(char)
        else:
            if int(h[i], 16) >= 8:
                checksum_addr.append(char.upper())
            else:
                checksum_addr.append(char.lower())
    return "0x" + "".join(checksum_addr)


# =====================================================================
# Функции деривации адресов и проверки баланса
# =====================================================================

def derive_addresses(seed_bytes: bytes) -> dict:
    """
    Деривация Bitcoin (m/44'/0'/0'/0/0) Legacy P2PKH и Ethereum (m/44'/60'/0'/0/0) адресов.
    Пытается использовать bip_utils, затем hdwallet, затем eth_account + bit,
    и в качестве окончательного безотказного fallback - чистый Python.
    """
    # 1. Попытка деривации через bip_utils
    try:
        from bip_utils import Bip44, Bip44Coins, Bip44Changes

        bip44_mst_btc = Bip44.FromSeed(seed_bytes, Bip44Coins.BITCOIN)
        bip44_addr_btc = bip44_mst_btc.Purpose().Coin().Account(0).Change(Bip44Changes.CHAIN_EXT).AddressIndex(0)
        btc_address = bip44_addr_btc.PublicKey().ToAddress()

        bip44_mst_eth = Bip44.FromSeed(seed_bytes, Bip44Coins.ETHEREUM)
        bip44_addr_eth = bip44_mst_eth.Purpose().Coin().Account(0).Change(Bip44Changes.CHAIN_EXT).AddressIndex(0)
        eth_address = bip44_addr_eth.PublicKey().ToAddress()

        return {"btc": btc_address, "eth": eth_address}
    except ImportError:
        pass
    except Exception:
        pass

    # 2. Попытка деривации через hdwallet
    try:
        from hdwallet import HDWallet
        from hdwallet.symbols import BTC, ETH

        hd_btc = HDWallet(symbol=BTC)
        try:
            hd_btc.from_seed(seed_bytes)
        except Exception:
            hd_btc.from_seed(seed_bytes.hex())
        hd_btc.from_path("m/44'/0'/0'/0/0")
        btc_address = hd_btc.p2pkh_address()

        hd_eth = HDWallet(symbol=ETH)
        try:
            hd_eth.from_seed(seed_bytes)
        except Exception:
            hd_eth.from_seed(seed_bytes.hex())
        hd_eth.from_path("m/44'/60'/0'/0/0")
        eth_address = hd_eth.address()

        return {"btc": btc_address, "eth": eth_address}
    except ImportError:
        pass
    except Exception:
        pass

    # 3. Попытка деривации через eth_account + bit
    try:
        from eth_account import Account
        from bit import Key

        # Вычисляем приватный ключ BTC и конвертируем в WIF
        btc_priv = _derive_path(seed_bytes, "m/44'/0'/0'/0/0")
        wif = _private_key_to_wif(btc_priv)
        key = Key(wif)
        btc_address = key.address

        # Вычисляем приватный ключ ETH и загружаем в eth_account
        eth_priv = _derive_path(seed_bytes, "m/44'/60'/0'/0/0")
        account = Account.from_key(eth_priv)
        eth_address = account.address

        return {"btc": btc_address, "eth": eth_address}
    except ImportError:
        pass
    except Exception:
        pass

    # 4. Окончательный безотказный fallback: Чистый Python (BIP32 + secp256k1 + RIPEMD160 + Keccak-256)
    try:
        # Деривация BTC Legacy P2PKH
        btc_priv = _derive_path(seed_bytes, "m/44'/0'/0'/0/0")
        pubkey_compressed = _get_compressed_pubkey(btc_priv)
        sha = hashlib.sha256(pubkey_compressed).digest()
        h = hashlib.new('ripemd160', sha).digest()
        version_h = b'\x00' + h
        checksum = hashlib.sha256(hashlib.sha256(version_h).digest()).digest()[:4]
        btc_address = _base58_encode(version_h + checksum)

        # Деривация Ethereum (с EIP-55 контрольной суммой)
        eth_priv = _derive_path(seed_bytes, "m/44'/60'/0'/0/0")
        scalar = int.from_bytes(eth_priv, 'big')
        x, y = _multiply_point(scalar)
        pubkey_uncompressed = x.to_bytes(32, 'big') + y.to_bytes(32, 'big')
        eth_hash = keccak_256(pubkey_uncompressed)
        eth_addr_raw = eth_hash[-20:].hex()
        eth_address = to_checksum_address(eth_addr_raw)

        return {"btc": btc_address, "eth": eth_address}
    except Exception as e:
        raise RuntimeError(f"Критическая ошибка при деривации адресов: {e}") from e


def check_balance(addresses: dict) -> dict:
    """
    Проверка баланса Bitcoin и Ethereum через публичные API без авторизации.
    Таймаут 10 секунд.
    """
    balances = {"btc": 0.0, "eth": 0.0}

    # 1. Проверка BTC
    btc_address = addresses.get("btc")
    if btc_address:
        try:
            url = f"https://blockchain.info/balance?active={btc_address}"
            res = requests.get(url, timeout=10)
            data = res.json()
            if btc_address in data:
                balances["btc"] = float(data[btc_address].get("final_balance", 0)) / 1e8
        except (requests.RequestException, ValueError, KeyError):
            pass

    # 2. Проверка ETH
    eth_address = addresses.get("eth")
    if eth_address:
        etherscan_success = False
        try:
            url = f"https://api.etherscan.io/api?module=account&action=balance&address={eth_address}&tag=latest"
            res = requests.get(url, timeout=10)
            data = res.json()
            if data.get("status") == "1" and "result" in data:
                balances["eth"] = float(data["result"]) / 1e18
                etherscan_success = True
        except (requests.RequestException, ValueError, KeyError):
            pass

        # В случае неудачи или лимитов Etherscan - делаем запрос на Ankr JSON-RPC
        if not etherscan_success:
            try:
                rpc_url = "https://rpc.ankr.com/eth"
                payload = {
                    "jsonrpc": "2.0",
                    "method": "eth_getBalance",
                    "params": [eth_address, "latest"],
                    "id": 1
                }
                headers = {"Content-Type": "application/json"}
                res = requests.post(rpc_url, json=payload, headers=headers, timeout=10)
                data = res.json()
                if "result" in data:
                    balance_hex = data["result"]
                    if balance_hex.startswith("0x"):
                        balance_wei = int(balance_hex, 16)
                    else:
                        balance_wei = int(balance_hex)
                    balances["eth"] = float(balance_wei) / 1e18
            except (requests.RequestException, ValueError, KeyError):
                pass

    return balances


# =====================================================================
# Консольный режим (CLI Runner)
# =====================================================================

def run(count: int = 100, delay: float = 1.0, output_file: str = "found.txt"):
    """Основной цикл генерации, деривации адресов и проверки балансов (для CLI)."""
    padding = len(str(count))

    for i in range(1, count + 1):
        try:
            # Генерация
            phrase = Bip39Manager.generate(24)

            # Валидация
            if not Bip39Manager.validate(phrase):
                continue

            # Получение seed-байтов
            seed_bytes = Bip39Manager.derive_seed(phrase)

            # Деривация адресов
            addresses = derive_addresses(seed_bytes)

            # Проверка балансов
            balances = check_balance(addresses)

            # Вывод в консоль
            print(f"[{i:0{padding}d}/{count}] {phrase}")
            print(f"BTC: {addresses['btc']} | Balance: {balances['btc']:.8f} BTC")
            print(f"ETH: {addresses['eth']} | Balance: {balances['eth']:.18f} ETH")

            # Запись при обнаружении баланса
            if balances["btc"] > 0.0 or balances["eth"] > 0.0:
                print("\n[!!!] НАЙДЕН БАЛАНС!\n")
                timestamp = datetime.datetime.now().isoformat()
                with open(output_file, "a", encoding="utf-8") as f:
                    f.write(f"Timestamp: {timestamp}\n")
                    f.write(f"Mnemonic: {phrase}\n")
                    f.write(f"BTC Address: {addresses['btc']} | Balance: {balances['btc']:.8f} BTC\n")
                    f.write(f"ETH Address: {addresses['eth']} | Balance: {balances['eth']:.18f} ETH\n")
                    f.write("-" * 80 + "\n")

        except Exception as e:
            print(f"Ошибка в итерации {i}: {e}", file=sys.stderr)

        # Пауза между запросами
        if i < count:
            time.sleep(0.001)


# =====================================================================
# Графический интерфейс (GUI Mode)
# =====================================================================

def launch_gui() -> None:
    """Запуск графического интерфейса пользователя (Tkinter GUI)."""
    try:
        import tkinter as tk
        from tkinter import ttk, messagebox, filedialog
        import threading
    except ImportError:
        print("[-] Ошибка: Требуется установить пакет Tkinter для работы GUI.", file=sys.stderr)
        sys.exit(1)

    # Цветовая гамма "Dark Cyber" для графического интерфейса
    BG_DARK = "#121212"
    BG_CARD = "#1E1E1E"
    ACCENT_GREEN = "#00E676"
    ACCENT_BLUE = "#29B6F6"
    ACCENT_RED = "#FF1744"
    TEXT_WHITE = "#FFFFFF"
    TEXT_MUTED = "#B0BEC5"
    ENTRY_BG = "#2A2A2A"
    BORDER_COLOR = "#333333"

    root = tk.Tk()
    root.title("BIP-39 Seed Checker & Balance Finder")
    root.geometry("1000x680")
    root.configure(bg=BG_DARK)

    # Глобальные переменные состояния GUI
    is_running = False
    found_wallets_data = []

    # Стиль ttk
    style = ttk.Style()
    style.theme_use("clam")
    style.configure("TProgressbar", thickness=8, troughcolor=BG_CARD, color=ACCENT_BLUE)

    # Вспомогательные функции анимации ховера
    def on_enter(e):
        e.widget["background"] = ENTRY_BG

    def on_leave(e):
        e.widget["background"] = BG_CARD

    # Функция безопасного вывода сообщений в лог на главном потоке
    def log_message(msg: str, color_tag: str = "white") -> None:
        def update():
            log_text.configure(state="normal")
            log_text.insert("end", msg + "\n", color_tag)
            log_text.see("end")
            log_text.configure(state="disabled")
        root.after(0, update)

    # Функция обновления статус-панели и статистики
    def update_stats(checked: int, total: int, found: int, status_text: str, status_color: str) -> None:
        def update():
            checked_label.config(text=f"Проверено: {checked} / {total}")
            found_label.config(text=f"Найдено: {found}", fg=ACCENT_GREEN if found > 0 else TEXT_WHITE)
            status_label.config(text=f"Статус: {status_text}", fg=status_color)
            if total > 0:
                progress_var.set((checked / total) * 100)
            else:
                progress_var.set(0)
        root.after(0, update)

    # Восстановление кнопок после завершения работы
    def reset_ui_state() -> None:
        def update():
            nonlocal is_running
            is_running = False
            start_btn.configure(state="normal")
            stop_btn.configure(state="disabled")
            count_entry.configure(state="normal")
            delay_entry.configure(state="normal")
            output_entry.configure(state="normal")
            browse_btn.configure(state="normal")
        root.after(0, update)

    # Обзор выходного файла
    def browse_output_file() -> None:
        filepath = filedialog.asksaveasfilename(
            defaultextension=".txt",
            filetypes=[("Text Files", "*.txt"), ("All Files", "*.*")],
            initialfile=output_entry.get()
        )
        if filepath:
            output_entry.delete(0, "end")
            output_entry.insert(0, filepath)

    # Фоновый поток выполнения проверки
    def run_checking():
        nonlocal is_running, found_wallets_data
        
        # Парсинг настроек
        try:
            count = int(count_entry.get())
            if count <= 0:
                raise ValueError()
        except ValueError:
            messagebox.showerror("Ошибка", "Количество фраз должно быть целым положительным числом.")
            reset_ui_state()
            return

        try:
            delay = float(delay_entry.get())
            if delay < 0:
                raise ValueError()
        except ValueError:
            messagebox.showerror("Ошибка", "Задержка должна быть неотрицательным числом.")
            reset_ui_state()
            return

        output_file = output_entry.get().strip()
        if not output_file:
            messagebox.showerror("Ошибка", "Укажите файл для вывода результатов.")
            reset_ui_state()
            return

        # Инициализация цикла проверки
        update_stats(0, count, len(found_wallets_data), "Запущено", ACCENT_GREEN)
        log_message("=== ЗАПУСК ПРОВЕРКИ ===", "blue")
        
        padding = len(str(count))
        found_count = len(found_wallets_data)

        for i in range(1, count + 1):
            if not is_running:
                log_message("=== ПРОВЕРКА ПРИОСТАНОВЛЕНА ПОЛЬЗОВАТЕЛЕМ ===", "red")
                break

            try:
                # Генерация BIP-39 фразы
                phrase = Bip39Manager.generate(24)

                # Валидация
                if not Bip39Manager.validate(phrase):
                    continue

                # Деривация seed-байтов
                seed_bytes = Bip39Manager.derive_seed(phrase)

                # Деривация адресов
                addresses = derive_addresses(seed_bytes)

                # Проверка балансов
                balances = check_balance(addresses)

                # Вывод в лог
                log_message(f"[{i:0{padding}d}/{count}] {phrase}", "white")
                log_message(f"BTC: {addresses['btc']} | Balance: {balances['btc']:.8f} BTC", "muted")
                log_message(f"ETH: {addresses['eth']} | Balance: {balances['eth']:.18f} ETH", "muted")

                # Обработка найденного баланса
                if balances["btc"] > 0.0 or balances["eth"] > 0.0:
                    found_count += 1
                    log_message("[!!!] НАЙДЕН БАЛАНС!", "green")
                    log_message(f"BTC: {balances['btc']:.8f} BTC | ETH: {balances['eth']:.18f} ETH", "green")

                    wallet_info = {
                        "phrase": phrase,
                        "btc_addr": addresses["btc"],
                        "btc_bal": balances["btc"],
                        "eth_addr": addresses["eth"],
                        "eth_bal": balances["eth"]
                    }
                    found_wallets_data.append(wallet_info)

                    # Добавление элемента в список найденных в GUI на главном потоке
                    def add_item(w):
                        found_listbox.insert("end", f"{w['phrase'][:25]}... (BTC: {w['btc_bal']:.4f} | ETH: {w['eth_bal']:.4f})")
                    root.after(0, lambda: add_item(wallet_info))

                    # Запись в файл
                    timestamp = datetime.datetime.now().isoformat()
                    with open(output_file, "a", encoding="utf-8") as f:
                        f.write(f"Timestamp: {timestamp}\n")
                        f.write(f"Mnemonic: {phrase}\n")
                        f.write(f"BTC Address: {addresses['btc']} | Balance: {balances['btc']:.8f} BTC\n")
                        f.write(f"ETH Address: {addresses['eth']} | Balance: {balances['eth']:.18f} ETH\n")
                        f.write("-" * 80 + "\n")

            except Exception as e:
                log_message(f"Ошибка в итерации {i}: {e}", "red")

            # Обновление прогресса
            update_stats(i, count, found_count, "Запущено", ACCENT_GREEN)

            # Задержка с периодической проверкой флага остановки
            if i < count:
                sleep_time = delay
                while sleep_time > 0:
                    if not is_running:
                        break
                    time.sleep(min(0.1, sleep_time))
                    sleep_time -= 0.1

        # Окончание проверки
        if is_running:
            log_message("=== ПРОВЕРКА ЗАВЕРШЕНА ===", "blue")
            update_stats(count, count, found_count, "Завершено", ACCENT_BLUE)
        else:
            update_stats(i - 1, count, found_count, "Остановлен", ACCENT_RED)

        reset_ui_state()

    # События на кнопках GUI
    def start_checking() -> None:
        nonlocal is_running
        if is_running:
            return
        is_running = True
        start_btn.configure(state="disabled")
        stop_btn.configure(state="normal")
        count_entry.configure(state="disabled")
        delay_entry.configure(state="disabled")
        output_entry.configure(state="disabled")
        browse_btn.configure(state="disabled")
        
        # Запуск фонового потока
        threading.Thread(target=run_checking, daemon=True).start()

    def stop_checking() -> None:
        nonlocal is_running
        is_running = False
        status_label.config(text="Статус: Останавливается...", fg=ACCENT_RED)

    def clear_log() -> None:
        log_text.configure(state="normal")
        log_text.delete("1.0", "end")
        log_text.configure(state="disabled")

    def copy_found_wallet() -> None:
        try:
            idx = found_listbox.curselection()[0]
            wallet = found_wallets_data[idx]
            wallet_info_str = (
                f"Mnemonic: {wallet['phrase']}\n"
                f"BTC Address: {wallet['btc_addr']} | Balance: {wallet['btc_bal']:.8f} BTC\n"
                f"ETH Address: {wallet['eth_addr']} | Balance: {wallet['eth_bal']:.18f} ETH"
            )
            root.clipboard_clear()
            root.clipboard_append(wallet_info_str)
            messagebox.showinfo("Успех", "Реквизиты кошелька успешно скопированы в буфер обмена.")
        except IndexError:
            messagebox.showwarning("Внимание", "Пожалуйста, выберите кошелек из списка найденных.")

    # Создание структуры UI
    main_frame = tk.Frame(root, bg=BG_DARK, padx=15, pady=15)
    main_frame.pack(fill="both", expand=True)

    # 1. Панель настроек (Settings Panel)
    settings_frame = tk.LabelFrame(
        main_frame, text=" Настройки ", bg=BG_DARK, fg=TEXT_WHITE,
        font=("Consolas", 10, "bold"), bd=1, relief="solid", padx=10, pady=10
    )
    settings_frame.pack(fill="x", pady=(0, 10))

    # Grid columns
    settings_frame.columnconfigure(1, weight=1)
    settings_frame.columnconfigure(4, weight=2)

    # Count Entry
    count_label = tk.Label(settings_frame, text="Количество:", bg=BG_DARK, fg=TEXT_MUTED, font=("Consolas", 10))
    count_label.grid(row=0, column=0, sticky="w", padx=(0, 5))
    count_entry = tk.Entry(settings_frame, bg=ENTRY_BG, fg=TEXT_WHITE, insertbackground=TEXT_WHITE, bd=1, relief="solid", font=("Consolas", 10), width=10)
    count_entry.insert(0, "100")
    count_entry.grid(row=0, column=1, sticky="w", padx=(0, 20))

    # Delay Entry
    delay_label = tk.Label(settings_frame, text="Задержка (сек):", bg=BG_DARK, fg=TEXT_MUTED, font=("Consolas", 10))
    delay_label.grid(row=0, column=2, sticky="w", padx=(0, 5))
    delay_entry = tk.Entry(settings_frame, bg=ENTRY_BG, fg=TEXT_WHITE, insertbackground=TEXT_WHITE, bd=1, relief="solid", font=("Consolas", 10), width=8)
    delay_entry.insert(0, "1.0")
    delay_entry.grid(row=0, column=3, sticky="w", padx=(0, 20))

    # Output Entry
    output_label = tk.Label(settings_frame, text="Файл вывода:", bg=BG_DARK, fg=TEXT_MUTED, font=("Consolas", 10))
    output_label.grid(row=0, column=4, sticky="w", padx=(0, 5))
    output_entry = tk.Entry(settings_frame, bg=ENTRY_BG, fg=TEXT_WHITE, insertbackground=TEXT_WHITE, bd=1, relief="solid", font=("Consolas", 10))
    output_entry.insert(0, "found.txt")
    output_entry.grid(row=0, column=5, sticky="ew", padx=(0, 10))

    # Browse Button
    browse_btn = tk.Button(
        settings_frame, text="Обзор...", bg=BG_CARD, fg=TEXT_WHITE,
        activebackground=ENTRY_BG, activeforeground=TEXT_WHITE, bd=1, relief="solid",
        font=("Consolas", 9, "bold"), command=browse_output_file
    )
    browse_btn.grid(row=0, column=6, sticky="e")
    browse_btn.bind("<Enter>", on_enter)
    browse_btn.bind("<Leave>", on_leave)

    # 2. Панель управления и статус-бар
    control_frame = tk.Frame(main_frame, bg=BG_DARK)
    control_frame.pack(fill="x", pady=(0, 10))

    # Buttons Frame
    buttons_frame = tk.Frame(control_frame, bg=BG_DARK)
    buttons_frame.pack(side="left")

    start_btn = tk.Button(
        buttons_frame, text=" Запустить ", bg=BG_CARD, fg=ACCENT_GREEN,
        activebackground=ENTRY_BG, activeforeground=ACCENT_GREEN, bd=1, relief="solid",
        font=("Consolas", 10, "bold"), padx=10, command=start_checking
    )
    start_btn.pack(side="left", padx=(0, 10))
    start_btn.bind("<Enter>", on_enter)
    start_btn.bind("<Leave>", on_leave)

    stop_btn = tk.Button(
        buttons_frame, text=" Остановить ", bg=BG_CARD, fg=ACCENT_RED,
        activebackground=ENTRY_BG, activeforeground=ACCENT_RED, bd=1, relief="solid",
        font=("Consolas", 10, "bold"), padx=10, state="disabled", command=stop_checking
    )
    stop_btn.pack(side="left", padx=(0, 10))
    stop_btn.bind("<Enter>", on_enter)
    stop_btn.bind("<Leave>", on_leave)

    clear_btn = tk.Button(
        buttons_frame, text=" Очистить лог ", bg=BG_CARD, fg=TEXT_WHITE,
        activebackground=ENTRY_BG, activeforeground=TEXT_WHITE, bd=1, relief="solid",
        font=("Consolas", 10, "bold"), padx=10, command=clear_log
    )
    clear_btn.pack(side="left")
    clear_btn.bind("<Enter>", on_enter)
    clear_btn.bind("<Leave>", on_leave)

    # Stats Frame
    stats_frame = tk.Frame(control_frame, bg=BG_DARK)
    stats_frame.pack(side="right")

    status_label = tk.Label(stats_frame, text="Статус: Остановлен", bg=BG_DARK, fg=ACCENT_RED, font=("Consolas", 10, "bold"))
    status_label.pack(side="right", padx=(20, 0))

    found_label = tk.Label(stats_frame, text="Найдено: 0", bg=BG_DARK, fg=TEXT_WHITE, font=("Consolas", 10, "bold"))
    found_label.pack(side="right", padx=(20, 0))

    checked_label = tk.Label(stats_frame, text="Проверено: 0 / 100", bg=BG_DARK, fg=TEXT_MUTED, font=("Consolas", 10))
    checked_label.pack(side="right")

    # Прогресс-бар
    progress_var = tk.DoubleVar()
    progress_bar = ttk.Progressbar(main_frame, variable=progress_var, style="TProgressbar", mode="determinate")
    progress_bar.pack(fill="x", pady=(0, 10))

    # 3. Контентная зона (Log & Found Listbox)
    content_frame = tk.Frame(main_frame, bg=BG_DARK)
    content_frame.pack(fill="both", expand=True)

    content_frame.rowconfigure(0, weight=1)
    content_frame.columnconfigure(0, weight=3)  # Лог занимает 3/5 пространства
    content_frame.columnconfigure(1, weight=2)  # Список найденных - 2/5

    # Лог (Log Area)
    log_container = tk.LabelFrame(
        content_frame, text=" Лог проверки ", bg=BG_DARK, fg=TEXT_WHITE,
        font=("Consolas", 10, "bold"), bd=1, relief="solid", padx=10, pady=10
    )
    log_container.grid(row=0, column=0, sticky="nsew", padx=(0, 5))

    log_text = tk.Text(
        log_container, bg=BG_CARD, fg=TEXT_WHITE, insertbackground=TEXT_WHITE,
        bd=0, font=("Consolas", 9), wrap="word", state="disabled"
    )
    log_scroll = ttk.Scrollbar(log_container, orient="vertical", command=log_text.yview)
    log_text.configure(yscrollcommand=log_scroll.set)

    log_text.pack(side="left", fill="both", expand=True)
    log_scroll.pack(side="right", fill="y")

    # Настройка цветовых тегов для вывода логов
    log_text.tag_config("white", foreground=TEXT_WHITE)
    log_text.tag_config("muted", foreground=TEXT_MUTED)
    log_text.tag_config("green", foreground=ACCENT_GREEN, font=("Consolas", 9, "bold"))
    log_text.tag_config("blue", foreground=ACCENT_BLUE, font=("Consolas", 9, "bold"))
    log_text.tag_config("red", foreground=ACCENT_RED, font=("Consolas", 9, "bold"))

    # Найденные кошельки (Found Area)
    found_container = tk.LabelFrame(
        content_frame, text=" Найденные кошельки с балансом ", bg=BG_DARK, fg=TEXT_WHITE,
        font=("Consolas", 10, "bold"), bd=1, relief="solid", padx=10, pady=10
    )
    found_container.grid(row=0, column=1, sticky="nsew", padx=(5, 0))

    list_frame = tk.Frame(found_container, bg=BG_DARK)
    list_frame.pack(fill="both", expand=True, pady=(0, 10))

    found_listbox = tk.Listbox(
        list_frame, bg=BG_CARD, fg=ACCENT_GREEN, selectbackground=ENTRY_BG,
        selectforeground=TEXT_WHITE, bd=0, font=("Consolas", 9), highlightthickness=0
    )
    found_scroll = ttk.Scrollbar(list_frame, orient="vertical", command=found_listbox.yview)
    found_listbox.configure(yscrollcommand=found_scroll.set)

    found_listbox.pack(side="left", fill="both", expand=True)
    found_scroll.pack(side="right", fill="y")

    copy_btn = tk.Button(
        found_container, text="Копировать реквизиты кошелька", bg=BG_CARD, fg=TEXT_WHITE,
        activebackground=ENTRY_BG, activeforeground=TEXT_WHITE, bd=1, relief="solid",
        font=("Consolas", 10, "bold"), command=copy_found_wallet
    )
    copy_btn.pack(fill="x")
    copy_btn.bind("<Enter>", on_enter)
    copy_btn.bind("<Leave>", on_leave)

    # Первоначальный лог-приветствие
    log_message("=== BIP-39 Seed Checker & Balance Finder Инициализирован ===", "blue")
    log_message("Укажите параметры проверки в верхней панели и нажмите кнопку 'Запустить'.", "muted")
    log_message("Найденные кошельки с положительным балансом автоматически сохраняются в файл результатов.", "muted")
    log_message("Для копирования полных данных выберите кошелек из правого списка и нажмите кнопку снизу.", "muted")

    root.mainloop()


# =====================================================================
# Точка входа (Entrypoint)
# =====================================================================

if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description="BIP-39 Seed Generator & Balance Checker")
    parser.add_argument("--count", type=int, default=100, help="Количество seed-фраз для проверки")
    parser.add_argument("--delay", type=float, default=1.0, help="Задержка между запросами (сек)")
    parser.add_argument("--output", type=str, default="found.txt", help="Файл для записи найденных кошельков")
    parser.add_argument("--gui", action="store_true", help="Запустить в режиме графического интерфейса (GUI)")
    args = parser.parse_args()

    # Запускаем GUI если передан флаг --gui или если скрипт запущен без аргументов командной строки
    if len(sys.argv) == 1 or args.gui:
        launch_gui()
    else:
        run(count=args.count, delay=args.delay, output_file=args.output)

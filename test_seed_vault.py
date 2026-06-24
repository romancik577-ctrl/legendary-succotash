import unittest
import os
import shutil
import tempfile
import json
from seed_vault import (
    GF256, ShamirSecretSharing, Bip39Manager, KDFManager, AEADCipher,
    MLKEMManager, encode_share, decode_share, get_metadata_aad, HAS_MLKEM
)


class TestSeedVault(unittest.TestCase):
    def setUp(self):
        self.test_dir = tempfile.mkdtemp()
        self.sample_entropy = os.urandom(32)  # Эквивалент 24 слов BIP-39
        self.sample_password = "SuperStrongSecurityPassword2026!"

    def tearDown(self):
        shutil.rmtree(self.test_dir)

    def test_gf256_arithmetic(self):
        """Проверка базовой математики поля GF(256)"""
        self.assertEqual(GF256.add(10, 20), 10 ^ 20)
        # Умножение единицы на любое число
        self.assertEqual(GF256.mul(1, 150), 150)
        # Умножение на ноль
        self.assertEqual(GF256.mul(0, 150), 0)
        # Обратимость умножения и деления
        a, b = 120, 55
        c = GF256.mul(a, b)
        self.assertEqual(GF256.div(c, b), a)

    def test_sss_roundtrip(self):
        """Тестирование раздачи и воссоединения долей секрета Шамира"""
        n, k = 5, 3
        shares = ShamirSecretSharing.split(self.sample_entropy, n, k)
        self.assertEqual(len(shares), n)

        # 1. Воссоединение по полному набору долей
        recovered = ShamirSecretSharing.combine(shares)
        self.assertEqual(recovered, self.sample_entropy)

        # 2. Воссоединение по пороговому значению k долей
        recovered_k = ShamirSecretSharing.combine(shares[:k])
        self.assertEqual(recovered_k, self.sample_entropy)

        # 3. Воссоединение по недоверенному значению долей (k - 1)
        # Математически, результат не должен сойтись с оригиналом
        recovered_less = ShamirSecretSharing.combine(shares[:k - 1])
        self.assertNotEqual(recovered_less, self.sample_entropy)

    def test_bip39_generation_and_validation(self):
        """Проверка генерации, валидации и перехода в байты по стандарту BIP-39"""
        # Генерация 12, 18, 24 слов
        for count in [12, 18, 24]:
            phrase = Bip39Manager.generate(count)
            self.assertTrue(Bip39Manager.validate(phrase))
            self.assertEqual(len(phrase.split()), count)

            # Конвертация в энтропию и обратно
            entropy = Bip39Manager.mnemonic_to_entropy(phrase)
            reconstructed_phrase = Bip39Manager.entropy_to_mnemonic(entropy)
            self.assertEqual(phrase, reconstructed_phrase)

    def test_symmetric_ciphers_roundtrip(self):
        """Проверка всех AEAD алгоритмов классического шифрования"""
        algorithms = ["aes-256-gcm", "aes-256-gcm-siv", "chacha20-poly1305", "xchacha20-poly1305"]
        plaintext = b"Test secret seed phrase payload encryption."

        for algo in algorithms:
            key = os.urandom(32)
            nonce = os.urandom(24 if algo == "xchacha20-poly1305" else 12)
            aad = b"Metadata Binding AAD"

            # Зашифровать
            ciphertext = AEADCipher.encrypt(algo, key, nonce, plaintext, aad)
            # Расшифровать
            decrypted = AEADCipher.decrypt(algo, key, nonce, ciphertext, aad)
            self.assertEqual(plaintext, decrypted)

            # Проверка устойчивости к изменению AAD
            with self.assertRaises(ValueError):
                AEADCipher.decrypt(algo, key, nonce, ciphertext, aad + b"_modified")

            # Проверка устойчивости к порче шифротекста
            corrupted_ct = bytearray(ciphertext)
            corrupted_ct[0] ^= 1  # Искажение первого байта
            with self.assertRaises(ValueError):
                AEADCipher.decrypt(algo, key, nonce, bytes(corrupted_ct), aad)

    def test_kdf_derivations(self):
        """Проверка работоспособности функций вывода ключей (KDF)"""
        salt = os.urandom(16)

        # PBKDF2
        key_pbkdf2 = KDFManager.derive_key(self.sample_password, salt, algorithm="pbkdf2", iterations=10000)
        self.assertEqual(len(key_pbkdf2), 32)

        # Argon2id
        key_argon2 = KDFManager.derive_key(self.sample_password, salt, algorithm="argon2id", memory_kib=1024,
                                           time_cost=2, parallelism=1)
        self.assertEqual(len(key_argon2), 32)

    @unittest.skipUnless(HAS_MLKEM, "Криптографический бэкенд не поддерживает ML-KEM")
    def test_post_quantum_kem_roundtrip(self):
        """Интеграционный тест для постквантового шифрования ML-KEM"""
        for algo in ["mlkem512", "mlkem768", "mlkem1024"]:
            priv, pub = MLKEMManager.generate_keypair(algo)

            # Инкапсуляция на стороне отправителя
            shared_sec_sender, ct = MLKEMManager.encapsulate(algo, pub)

            # Декапсуляция на стороне получателя
            shared_sec_rec = MLKEMManager.decapsulate(algo, priv, ct)

            self.assertEqual(shared_sec_sender, shared_sec_rec)
            self.assertEqual(len(shared_sec_sender), 32)


if __name__ == "__main__":
    unittest.main()
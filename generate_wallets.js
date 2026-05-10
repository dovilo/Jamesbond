const crypto = require('crypto');

// ============================================
// Keccak-256 implementation (pure JS)
// ============================================
const KECCAK_ROUNDS = 24;
const RC = [
  [0x00000001, 0x00000000], [0x00008082, 0x00000000],
  [0x0000808a, 0x80000000], [0x80008000, 0x80000000],
  [0x0000808b, 0x00000000], [0x80000001, 0x00000000],
  [0x80008081, 0x80000000], [0x00008009, 0x80000000],
  [0x0000008a, 0x00000000], [0x00000088, 0x00000000],
  [0x80008009, 0x00000000], [0x8000000a, 0x00000000],
  [0x8000808b, 0x00000000], [0x0000008b, 0x80000000],
  [0x00008089, 0x80000000], [0x00008003, 0x80000000],
  [0x00008002, 0x80000000], [0x00000080, 0x80000000],
  [0x0000800a, 0x00000000], [0x8000000a, 0x80000000],
  [0x80008081, 0x80000000], [0x00008080, 0x80000000],
  [0x80000001, 0x00000000], [0x80008008, 0x80000000]
];

const ROTC = [
  [0, 0], [1, 0], [62, 0], [28, 0], [27, 0],
  [36, 0], [44, 0], [6, 0], [55, 0], [20, 0],
  [3, 0], [10, 0], [43, 0], [25, 0], [39, 0],
  [41, 0], [45, 0], [15, 0], [21, 0], [8, 0],
  [18, 0], [2, 0], [61, 0], [56, 0], [14, 0]
];

const PI = [0, 10, 20, 5, 15, 16, 1, 11, 21, 6, 7, 17, 2, 12, 22, 23, 8, 18, 3, 13, 14, 24, 9, 19, 4];
const ROTATIONS = [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14];

function keccak256(input) {
  const rate = 136; // (1600 - 256*2) / 8
  const capacity = 64;
  const outputLen = 32;
  
  // Padding
  let msg;
  if (Buffer.isBuffer(input)) {
    msg = input;
  } else {
    msg = Buffer.from(input);
  }
  
  const blockSize = rate;
  const paddedLen = Math.ceil((msg.length + 1) / blockSize) * blockSize;
  const padded = Buffer.alloc(paddedLen, 0);
  msg.copy(padded);
  padded[msg.length] = 0x01;
  padded[paddedLen - 1] |= 0x80;
  
  // State: 5x5 array of 64-bit integers (as pairs of 32-bit)
  const state = new Uint32Array(50); // 25 * 2
  
  // Absorb
  for (let offset = 0; offset < paddedLen; offset += blockSize) {
    for (let i = 0; i < blockSize / 8; i++) {
      const lo = padded.readUInt32LE(offset + i * 8);
      const hi = padded.readUInt32LE(offset + i * 8 + 4);
      state[i * 2] ^= lo;
      state[i * 2 + 1] ^= hi;
    }
    keccakF1600(state);
  }
  
  // Squeeze
  const output = Buffer.alloc(outputLen);
  for (let i = 0; i < outputLen / 8; i++) {
    output.writeUInt32LE(state[i * 2], i * 8);
    output.writeUInt32LE(state[i * 2 + 1], i * 8 + 4);
  }
  
  return output;
}

function keccakF1600(state) {
  for (let round = 0; round < 24; round++) {
    // Theta
    const C = new Uint32Array(10);
    for (let x = 0; x < 5; x++) {
      C[x * 2] = state[x * 2] ^ state[(x + 5) * 2] ^ state[(x + 10) * 2] ^ state[(x + 15) * 2] ^ state[(x + 20) * 2];
      C[x * 2 + 1] = state[x * 2 + 1] ^ state[(x + 5) * 2 + 1] ^ state[(x + 10) * 2 + 1] ^ state[(x + 15) * 2 + 1] ^ state[(x + 20) * 2 + 1];
    }
    
    for (let x = 0; x < 5; x++) {
      const x1 = (x + 1) % 5;
      const x4 = (x + 4) % 5;
      const dLo = C[x4 * 2] ^ ((C[x1 * 2] << 1) | (C[x1 * 2 + 1] >>> 31));
      const dHi = C[x4 * 2 + 1] ^ ((C[x1 * 2 + 1] << 1) | (C[x1 * 2] >>> 31));
      for (let y = 0; y < 25; y += 5) {
        state[(y + x) * 2] ^= dLo;
        state[(y + x) * 2 + 1] ^= dHi;
      }
    }
    
    // Rho and Pi
    const B = new Uint32Array(50);
    for (let i = 0; i < 25; i++) {
      const r = ROTATIONS[i];
      const pi = PI[i];
      if (r === 0) {
        B[pi * 2] = state[i * 2];
        B[pi * 2 + 1] = state[i * 2 + 1];
      } else if (r < 32) {
        B[pi * 2] = (state[i * 2] << r) | (state[i * 2 + 1] >>> (32 - r));
        B[pi * 2 + 1] = (state[i * 2 + 1] << r) | (state[i * 2] >>> (32 - r));
      } else {
        const r2 = r - 32;
        B[pi * 2] = (state[i * 2 + 1] << r2) | (state[i * 2] >>> (32 - r2));
        B[pi * 2 + 1] = (state[i * 2] << r2) | (state[i * 2 + 1] >>> (32 - r2));
      }
    }
    
    // Chi
    for (let y = 0; y < 25; y += 5) {
      for (let x = 0; x < 5; x++) {
        const x1 = (x + 1) % 5;
        const x2 = (x + 2) % 5;
        state[(y + x) * 2] = B[(y + x) * 2] ^ (~B[(y + x1) * 2] & B[(y + x2) * 2]);
        state[(y + x) * 2 + 1] = B[(y + x1) * 2 + 1] ^ (~B[(y + x1) * 2 + 1] & B[(y + x2) * 2 + 1]);
      }
    }
    
    // Fix Chi for high bits
    for (let y = 0; y < 25; y += 5) {
      for (let x = 0; x < 5; x++) {
        const x1 = (x + 1) % 5;
        const x2 = (x + 2) % 5;
        state[(y + x) * 2 + 1] = B[(y + x) * 2 + 1] ^ (~B[(y + x1) * 2 + 1] & B[(y + x2) * 2 + 1]);
      }
    }
    
    // Iota
    state[0] ^= RC[round][0];
    state[1] ^= RC[round][1];
  }
}

// ============================================
// Base58 Encoding (for Solana)
// ============================================
const BASE58_ALPHABET = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz';

function base58Encode(buffer) {
  const digits = [0];
  for (let i = 0; i < buffer.length; i++) {
    let carry = buffer[i];
    for (let j = 0; j < digits.length; j++) {
      carry += digits[j] << 8;
      digits[j] = carry % 58;
      carry = (carry / 58) | 0;
    }
    while (carry > 0) {
      digits.push(carry % 58);
      carry = (carry / 58) | 0;
    }
  }
  
  let result = '';
  for (let i = 0; i < buffer.length && buffer[i] === 0; i++) {
    result += '1';
  }
  for (let i = digits.length - 1; i >= 0; i--) {
    result += BASE58_ALPHABET[digits[i]];
  }
  return result;
}

// ============================================
// Generate EVM Wallet
// ============================================
function generateEVMWallet() {
  const privateKey = crypto.randomBytes(32);
  const privateKeyHex = '0x' + privateKey.toString('hex');
  
  // Get public key from private key using secp256k1
  const ecdh = crypto.createECDH('secp256k1');
  ecdh.setPrivateKey(privateKey);
  const publicKey = ecdh.getPublicKey().slice(1); // Remove 04 prefix (uncompressed)
  
  // Keccak256 hash of public key, take last 20 bytes for address
  const hash = keccak256(publicKey);
  const address = '0x' + hash.slice(12).toString('hex');
  
  return {
    address: address,
    privateKey: privateKeyHex
  };
}

// ============================================
// Generate Solana Wallet
// ============================================
function generateSolanaWallet() {
  // Solana uses Ed25519 keypair
  const { publicKey, privateKey } = crypto.generateKeyPairSync('ed25519', {
    publicKeyEncoding: { type: 'spki', format: 'der' },
    privateKeyEncoding: { type: 'pkcs8', format: 'der' }
  });
  
  // Extract raw 32-byte private key from DER format (last 32 bytes of the PKCS8)
  const rawPrivateKey = privateKey.slice(-32);
  
  // Extract raw 32-byte public key from DER format (last 32 bytes of SPKI)
  const rawPublicKey = publicKey.slice(-32);
  
  // Solana keypair is 64 bytes: private key (32) + public key (32)
  const keypair = Buffer.concat([rawPrivateKey, rawPublicKey]);
  
  // Address is base58 encoded public key
  const address = base58Encode(rawPublicKey);
  
  // Private key as base58 (full 64 byte keypair like Phantom exports)
  const privateKeyBase58 = base58Encode(keypair);
  
  return {
    address: address,
    privateKey: privateKeyBase58,
    privateKeyArray: JSON.stringify(Array.from(keypair))
  };
}

// ============================================
// Generate Wallets
// ============================================
const evmWallet = generateEVMWallet();
const solWallet = generateSolanaWallet();

const output = `# Wallet Information
# Generated: ${new Date().toISOString()}
# WARNING: Keep this file PRIVATE! Never share your private keys!

## EVM Wallet (Ethereum/BSC/Polygon/etc)
- Address: ${evmWallet.address}
- Private Key: ${evmWallet.privateKey}

## Solana Wallet
- Address: ${solWallet.address}
- Private Key (Base58): ${solWallet.privateKey}
- Private Key (Array): ${solWallet.privateKeyArray}
`;

console.log(output);

// Write to file
const fs = require('fs');
fs.writeFileSync('wallets.txt', output);
console.log('\\n✅ Wallets saved to wallets.txt');

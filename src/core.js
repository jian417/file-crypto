/*!
 * 多格式混合包核心逻辑（分段识别 + LZ4 解码）
 * 可在 Node（module.exports）和浏览器（window.MixCore）复用。
 */
(function (root, factory) {
  if (typeof module === "object" && module.exports) module.exports = factory();
  else root.MixCore = factory();
})(typeof self !== "undefined" ? self : this, function () {
  "use strict";

  // ---------------- 基础读取 ----------------
  const u16 = (b, o) => b[o] | (b[o + 1] << 8);
  const u32 = (b, o) => (b[o] | (b[o + 1] << 8) | (b[o + 2] << 16) | (b[o + 3] << 24)) >>> 0;
  const u64 = (b, o) => u32(b, o) + u32(b, o + 4) * 4294967296;

  // ---------------- CRC32（7z 起始头校验） ----------------
  const CRC_TABLE = (function () {
    const t = new Uint32Array(256);
    for (let n = 0; n < 256; n++) {
      let c = n;
      for (let k = 0; k < 8; k++) c = (c & 1) ? (0xEDB88320 ^ (c >>> 1)) : (c >>> 1);
      t[n] = c >>> 0;
    }
    return t;
  })();
  function crc32(b, off, len) {
    let c = 0xFFFFFFFF;
    for (let i = off; i < off + len; i++) c = CRC_TABLE[(c ^ b[i]) & 0xFF] ^ (c >>> 8);
    return (c ^ 0xFFFFFFFF) >>> 0;
  }

  // ---------------- XXH32（LZ4 帧头校验） ----------------
  const XXH32 = (function () {
    const P1 = 0x9E3779B1, P2 = 0x85EBCA77, P3 = 0xC2B2AE3D, P4 = 0x27D4EB2F, P5 = 0x165667B1;
    const rotl = (x, r) => ((x << r) | (x >>> (32 - r))) >>> 0;
    const r32 = (b, i) => (b[i] | (b[i + 1] << 8) | (b[i + 2] << 16) | (b[i + 3] << 24)) >>> 0;
    const round = (acc, input) => { acc = (acc + Math.imul(input, P2)) >>> 0; acc = rotl(acc, 13); return Math.imul(acc, P1) >>> 0; };
    return function (bytes, off, len, seed) {
      seed = seed >>> 0;
      let i = off, end = off + len, h;
      if (len >= 16) {
        const limit = end - 16;
        let v1 = (seed + P1 + P2) >>> 0, v2 = (seed + P2) >>> 0, v3 = seed, v4 = (seed - P1) >>> 0;
        do {
          v1 = round(v1, r32(bytes, i)); i += 4;
          v2 = round(v2, r32(bytes, i)); i += 4;
          v3 = round(v3, r32(bytes, i)); i += 4;
          v4 = round(v4, r32(bytes, i)); i += 4;
        } while (i <= limit);
        h = (rotl(v1, 1) + rotl(v2, 7) + rotl(v3, 12) + rotl(v4, 18)) >>> 0;
      } else h = (seed + P5) >>> 0;
      h = (h + len) >>> 0;
      while (i + 4 <= end) { h = (h + Math.imul(r32(bytes, i), P3)) >>> 0; h = Math.imul(rotl(h, 17), P4) >>> 0; i += 4; }
      while (i < end) { h = (h + Math.imul(bytes[i], P5)) >>> 0; h = Math.imul(rotl(h, 11), P1) >>> 0; i++; }
      h ^= h >>> 15; h = Math.imul(h, P2) >>> 0; h ^= h >>> 13; h = Math.imul(h, P3) >>> 0; h ^= h >>> 16;
      return h >>> 0;
    };
  })();

  // ---------------- 7z ----------------
  function is7zAt(b, o) {
    return o + 32 <= b.length && b[o] === 0x37 && b[o + 1] === 0x7A && b[o + 2] === 0xBC &&
      b[o + 3] === 0xAF && b[o + 4] === 0x27 && b[o + 5] === 0x1C && b[o + 6] === 0x00 && b[o + 7] === 0x04;
  }
  function sevenZipLength(b, o) {
    if (!is7zAt(b, o)) return 0;
    if (crc32(b, o + 12, 20) !== u32(b, o + 8)) return 0;
    const nho = u64(b, o + 12), nhs = u64(b, o + 20);
    const len = 32 + nho + nhs;
    if (!isFinite(len) || len < 32) return 0;
    return len;
  }

  // ---------------- RAR ----------------
  const RAR4_SIG = [0x52, 0x61, 0x72, 0x21, 0x1A, 0x07, 0x00];
  const RAR5_SIG = [0x52, 0x61, 0x72, 0x21, 0x1A, 0x07, 0x01, 0x00];

  function isRar4At(b, o) {
    if (o + RAR4_SIG.length > b.length) return false;
    for (let i = 0; i < RAR4_SIG.length; i++) if (b[o + i] !== RAR4_SIG[i]) return false;
    return true;
  }
  function isRar5At(b, o) {
    if (o + RAR5_SIG.length > b.length) return false;
    for (let i = 0; i < RAR5_SIG.length; i++) if (b[o + i] !== RAR5_SIG[i]) return false;
    return true;
  }
  function isRarAt(b, o) { return isRar5At(b, o) || isRar4At(b, o); }

  // RAR5 变长整数（最高 63 位，够用于块大小）
  function rar5Vint(b, p, end) {
    let v = 0, shift = 0, i = p;
    while (i < end && shift < 63) {
      const x = b[i++];
      v += (x & 0x7F) * Math.pow(2, shift);
      if ((x & 0x80) === 0) return { v: v, next: i };
      shift += 7;
    }
    return null;
  }

  // RAR5：逐块跳过，遇到 type=5（end of archive）即结束
  function rar5Length(b, o) {
    if (!isRar5At(b, o)) return 0;
    let p = o + RAR5_SIG.length, guard = 0;
    while (p + 4 <= b.length && guard++ < 100000) {
      const hv = rar5Vint(b, p + 4, b.length);
      if (!hv) return 0;
      const headerSize = hv.v;
      const headerStart = hv.next;
      const headerEnd = headerStart + headerSize;
      if (headerSize < 3 || headerEnd > b.length) return 0;
      const t = rar5Vint(b, headerStart, headerEnd);
      if (!t) return 0;
      const f = rar5Vint(b, t.next, headerEnd);
      if (!f) return 0;
      let q = f.next, dataSize = 0;
      if (f.v & 0x01) { const e = rar5Vint(b, q, headerEnd); if (!e) return 0; q = e.next; }
      if (f.v & 0x02) { const d = rar5Vint(b, q, headerEnd); if (!d) return 0; dataSize = d.v; }
      const end = headerEnd + dataSize;
      if (end > b.length || end <= p) return 0;
      if (t.v === 5) return end - o;
      p = end;
    }
    return 0;
  }

  // RAR4：HEAD_CRC(2) type(1) flags(2) size(2) [+ADD_SIZE(4) 当 flags&0x8000]
  function rar4Length(b, o) {
    if (!isRar4At(b, o)) return 0;
    let p = o + RAR4_SIG.length, guard = 0;
    while (p + 7 <= b.length && guard++ < 100000) {
      const type = b[p + 2];
      const flags = u16(b, p + 3);
      const headSize = u16(b, p + 5);
      if (headSize < 7) return 0;
      let add = 0;
      if ((flags & 0x8000) && p + 11 <= b.length) add = u32(b, p + 7);
      const end = p + headSize + add;
      if (end > b.length || end <= p) return 0;
      if (type === 0x7B) return end - o; // ENDARC_HEAD
      p = end;
    }
    return 0;
  }

  function rarLength(b, o) {
    const l5 = rar5Length(b, o);
    if (l5 > 0) return l5;
    return rar4Length(b, o);
  }

  // ---------------- ZIP ----------------
  const isZipLocalAt = (b, o) => o + 4 <= b.length && b[o] === 0x50 && b[o + 1] === 0x4B && b[o + 2] === 0x03 && b[o + 3] === 0x04;
  const isZipEocdAt = (b, o) => o + 4 <= b.length && b[o] === 0x50 && b[o + 1] === 0x4B && b[o + 2] === 0x05 && b[o + 3] === 0x06;
  const isZipCdAt = (b, o) => o + 4 <= b.length && b[o] === 0x50 && b[o + 1] === 0x4B && b[o + 2] === 0x01 && b[o + 3] === 0x02;

  function zipInfo(b, start) {
    for (let e = start; e + 22 <= b.length; e++) {
      if (!isZipEocdAt(b, e)) continue;
      const commentLen = u16(b, e + 20);
      const end = e + 22 + commentLen;
      if (end > b.length) continue;
      const cdSize = u32(b, e + 12);
      const cdOffset = u32(b, e + 16);
      const actualCdPos = e - cdSize;
      if (actualCdPos < start) continue;
      if (cdSize !== 0 && !isZipCdAt(b, actualCdPos)) continue;
      const zipStart = actualCdPos - cdOffset;
      if (zipStart !== start) continue;
      return { end };
    }
    return null;
  }

  // ---------------- LZ4 帧 ----------------
  function parseFrameHeader(b, p) {
    if (p + 7 > b.length) return null;
    if (!(b[p] === 0x04 && b[p + 1] === 0x22 && b[p + 2] === 0x4D && b[p + 3] === 0x18)) return null;
    const flg = b[p + 4], bd = b[p + 5];
    if (((flg >> 6) & 3) !== 1) return null;
    if (flg & 0x02) return null;
    const bm = (bd >> 4) & 7;
    if (bm < 4 || bm > 7) return null;
    if (bd & 0x8F) return null;
    const bChecksum = (flg & 0x10) !== 0;
    const cSize = (flg & 0x08) !== 0;
    const cChecksum = (flg & 0x04) !== 0;
    const dict = (flg & 0x01) !== 0;
    const descLen = 2 + (cSize ? 8 : 0) + (dict ? 4 : 0);
    const descOff = p + 4, hcOff = descOff + descLen;
    if (hcOff + 1 > b.length) return null;
    if (((XXH32(b, descOff, descLen, 0) >>> 8) & 0xFF) !== b[hcOff]) return null;
    const maxBlock = 65536 * (1 << (2 * (bm - 4)));
    return { headerEnd: hcOff + 1, bChecksum, cChecksum, maxBlock };
  }

  const isSkippableAt = (b, o) => o + 4 <= b.length && b[o] >= 0x50 && b[o] <= 0x5F && b[o + 1] === 0x2A && b[o + 2] === 0x4D && b[o + 3] === 0x18;

  function isLz4StartAt(b, o) {
    if (parseFrameHeader(b, o)) return true;
    if (isSkippableAt(b, o)) {
      if (o + 8 > b.length) return false;
      const sz = u32(b, o + 4);
      return o + 8 + sz <= b.length;
    }
    return false;
  }

  // 只解析结构，求 LZ4 流结束位置（不解压）
  function skipLz4(b, o) {
    let p = o, frames = 0;
    while (p + 4 <= b.length) {
      const fh = parseFrameHeader(b, p);
      if (fh) {
        let q = fh.headerEnd;
        while (true) {
          if (q + 4 > b.length) return -1;
          const bs = u32(b, q); q += 4;
          if (bs === 0) break;
          const n = (bs & 0x7FFFFFFF) >>> 0;
          if (n <= 0) return -1;
          q += n;
          if (fh.bChecksum) q += 4;
          if (q > b.length) return -1;
        }
        if (fh.cChecksum) q += 4;
        if (q > b.length) return -1;
        p = q; frames++;
        continue;
      }
      if (isSkippableAt(b, p)) {
        if (p + 8 > b.length) return -1;
        const sz = u32(b, p + 4);
        p = p + 8 + sz;
        if (p > b.length) return -1;
        continue;
      }
      break;
    }
    return frames > 0 ? p : -1;
  }

  function lz4BlockDecode(src, s, n, dst) {
    let d = 0, end = s + n;
    while (s < end) {
      const token = src[s++];
      let litLen = token >> 4;
      if (litLen === 15) { let x; do { if (s >= end) throw new Error("LZ4 块截断"); x = src[s++]; litLen += x; } while (x === 255); }
      if (litLen > 0) {
        if (s + litLen > end) throw new Error("LZ4 块截断(字面量)");
        if (d + litLen > dst.length) throw new Error("LZ4 超出块上限");
        dst.set(src.subarray(s, s + litLen), d); s += litLen; d += litLen;
      }
      if (s >= end) break;
      if (s + 2 > end) throw new Error("LZ4 块截断(offset)");
      const offset = src[s] | (src[s + 1] << 8); s += 2;
      if (offset === 0) throw new Error("LZ4 offset=0");
      let matchLen = token & 0x0F;
      if (matchLen === 15) { let x; do { if (s >= end) throw new Error("LZ4 块截断(match)"); x = src[s++]; matchLen += x; } while (x === 255); }
      matchLen += 4;
      let match = d - offset;
      if (match < 0) throw new Error("LZ4 回溯越界");
      if (d + matchLen > dst.length) throw new Error("LZ4 超出块上限(2)");
      for (let k = 0; k < matchLen; k++) dst[d++] = dst[match++];
    }
    return d;
  }

  // 解压 [start,end) 的 LZ4 流，返回 Uint8Array
  function lz4Decode(b, start, end) {
    let p = start;
    const chunks = [];
    let total = 0;
    while (p < end) {
      const fh = parseFrameHeader(b, p);
      if (fh) {
        let q = fh.headerEnd;
        const dst = new Uint8Array(fh.maxBlock);
        while (true) {
          const bs = u32(b, q); q += 4;
          if (bs === 0) break;
          const unc = (bs >>> 31) === 1;
          const n = (bs & 0x7FFFFFFF) >>> 0;
          if (unc) { chunks.push(b.slice(q, q + n)); total += n; }
          else { const prod = lz4BlockDecode(b, q, n, dst); chunks.push(dst.slice(0, prod)); total += prod; }
          q += n;
          if (fh.bChecksum) q += 4;
        }
        if (fh.cChecksum) q += 4;
        p = q;
        continue;
      }
      if (isSkippableAt(b, p)) {
        const sz = u32(b, p + 4); p = p + 8 + sz; continue;
      }
      break;
    }
    const out = new Uint8Array(total);
    let o = 0;
    for (const c of chunks) { out.set(c, o); o += c.length; }
    return out;
  }

  // ---------------- 分段识别 ----------------
  function probeAt(b, c) {
    if (c >= b.length) return null;
    // 7z
    if (b[c] === 0x37) {
      const len = sevenZipLength(b, c);
      if (len > 0 && c + len <= b.length) return { format: "7z", start: c, end: c + len };
    }
    // rar（RAR4 / RAR5）
    if (b[c] === 0x52) {
      let len = rarLength(b, c);
      if (len <= 0) {
        // 加密头(-hp)等无法静态遍历时，退到下一个可识别签名或文件末尾
        const n = findNextStart(b, c + 1);
        len = (n > c ? n : b.length) - c;
      }
      if (len > 0 && c + len <= b.length) return { format: "rar", start: c, end: c + len };
    }
    // zip
    if (isZipLocalAt(b, c)) {
      const z = zipInfo(b, c);
      if (z && z.end > c) return { format: "zip", start: c, end: z.end };
    }
    // lz4
    if ((b[c] === 0x04 && b[c + 1] === 0x22 && b[c + 2] === 0x4D && b[c + 3] === 0x18) || isSkippableAt(b, c)) {
      const e = skipLz4(b, c);
      if (e > c) return { format: "lz4", start: c, end: e };
    }
    return null;
  }

  function findNextStart(b, from) {
    for (let i = from; i + 4 <= b.length; i++) {
      const v = b[i];
      if (v === 0x37) {
        const len = sevenZipLength(b, i);
        if (len > 0 && i + len <= b.length) return i;
      } else if (v === 0x52) {
        if (rarLength(b, i) > 0) return i;
      } else if (v === 0x50 && b[i + 1] === 0x4B && b[i + 2] === 0x03 && b[i + 3] === 0x04) {
        if (zipInfo(b, i)) return i;
      } else if (v === 0x04 && b[i + 1] === 0x22 && b[i + 2] === 0x4D && b[i + 3] === 0x18) {
        if (skipLz4(b, i) > i) return i;
      } else if (v >= 0x50 && v <= 0x5F && b[i + 1] === 0x2A && b[i + 2] === 0x4D && b[i + 3] === 0x18) {
        if (skipLz4(b, i) > i) return i;
      }
    }
    return -1;
  }

  // 返回分段数组：{format, start, end}
  function analyze(b) {
    const segs = [];
    let c = 0;
    let guard = 0;
    while (c < b.length && guard++ < 100000) {
      const s = probeAt(b, c);
      if (s) { segs.push(s); if (s.end <= c) break; c = s.end; continue; }
      const n = findNextStart(b, c + 1);
      if (n < 0) break;
      c = n;
    }
    return segs;
  }

  // 猜测 LZ4 解出的内容类型（用于展示）
  function detectPayloadType(u8) {
    const n = u8.length;
    if (n >= 6 && u8[0] === 0x37 && u8[1] === 0x7A && u8[2] === 0xBC && u8[3] === 0xAF && u8[4] === 0x27 && u8[5] === 0x1C) return "7z";
    if (isRarAt(u8, 0)) return "rar";
    if (n >= 4 && u8[0] === 0x50 && u8[1] === 0x4B && (u8[2] === 0x03 || u8[2] === 0x05)) return "zip";
    if (n >= 4 && u8[0] === 0x04 && u8[1] === 0x22 && u8[2] === 0x4D && u8[3] === 0x18) return "lz4";
    return "file";
  }

  // ---------------- 合并容器（尾部清单：顺序/文件名/格式/偏移/长度） ----------------
  const MIX_MAGIC = new Uint8Array([0x89, 0x4D, 0x49, 0x58, 0x50, 0x4B, 0x47, 0x0D, 0x0A, 0x1A, 0x0A, 0x00, 0x01, 0x00, 0x00, 0x00]);

  function utf8Encode(str) {
    if (typeof TextEncoder !== "undefined") return new TextEncoder().encode(str);
    const bin = unescape(encodeURIComponent(str));
    const u = new Uint8Array(bin.length);
    for (let i = 0; i < bin.length; i++) u[i] = bin.charCodeAt(i);
    return u;
  }
  function utf8Decode(u8) {
    if (typeof TextDecoder !== "undefined") return new TextDecoder().decode(u8);
    let s = "";
    for (let i = 0; i < u8.length; i++) s += String.fromCharCode(u8[i]);
    try { return decodeURIComponent(escape(s)); } catch (e) { return s; }
  }

  // footer = [CRC32(json)(4)][JSON(len)][len(4)][MAGIC(16)]，放在文件末尾
  function buildFooter(segments) {
    const obj = { v: 1, seg: segments.map(s => ({ n: s.name, f: s.format, o: s.offset, l: s.length })) };
    const json = utf8Encode(JSON.stringify(obj));
    const crc = crc32(json, 0, json.length);
    const out = new Uint8Array(4 + json.length + 4 + MIX_MAGIC.length);
    let p = 0;
    out[p++] = crc & 0xFF; out[p++] = (crc >>> 8) & 0xFF; out[p++] = (crc >>> 16) & 0xFF; out[p++] = (crc >>> 24) & 0xFF;
    out.set(json, p); p += json.length;
    out[p++] = json.length & 0xFF; out[p++] = (json.length >>> 8) & 0xFF; out[p++] = (json.length >>> 16) & 0xFF; out[p++] = (json.length >>> 24) & 0xFF;
    out.set(MIX_MAGIC, p);
    return out;
  }

  function readManifest(b) {
    const need = MIX_MAGIC.length + 4 + 4;
    if (b.length < need) return null;
    const mStart = b.length - MIX_MAGIC.length;
    for (let i = 0; i < MIX_MAGIC.length; i++) if (b[mStart + i] !== MIX_MAGIC[i]) return null;
    const len = u32(b, mStart - 4);
    if (len <= 0 || len > mStart - 4 - 4) return null;
    const jsonStart = mStart - 4 - len;
    const crcPos = jsonStart - 4;
    if (crcPos < 0) return null;
    if (crc32(b, jsonStart, len) !== u32(b, crcPos)) return null;
    let obj;
    try { obj = JSON.parse(utf8Decode(b.subarray(jsonStart, jsonStart + len))); } catch (e) { return null; }
    if (!obj || !Array.isArray(obj.seg)) return null;
    const segments = [];
    for (const s of obj.seg) {
      if (typeof s.o !== "number" || typeof s.l !== "number" || typeof s.f !== "string") return null;
      segments.push({ name: s.n || "segment", format: s.f, start: s.o, end: s.o + s.l, length: s.l });
    }
    return { segments, footerStart: crcPos, version: obj.v };
  }

  function detectFormat(b) {    if (b.length >= 32 && is7zAt(b, 0) && sevenZipLength(b, 0) > 0) return "7z";
    if (isRarAt(b, 0)) return "rar";
    if (isZipLocalAt(b, 0)) return "zip";
    if (b.length >= 4 && ((b[0] === 0x04 && b[1] === 0x22 && b[2] === 0x4D && b[3] === 0x18) || isSkippableAt(b, 0))) return "lz4";
    return "other";
  }

  function looksText(u8) {
    const n = Math.min(u8.length, 65536);
    if (n === 0) return false;
    let ctrl = 0;
    for (let i = 0; i < n; i++) {
      const b = u8[i];
      if (b === 0) return false;
      if (b < 32 && b !== 9 && b !== 10 && b !== 13) ctrl++;
    }
    return ctrl <= n * 0.02;
  }
  function guessExtension(u8) {
    const t = detectPayloadType(u8);
    if (t === "7z") return "7z";
    if (t === "rar") return "rar";
    if (t === "zip") return "zip";
    if (t === "lz4") return "lz4";
    return looksText(u8) ? "txt" : "bin";
  }

  // ---------------- 批量：组包 / 分组 / 命名 ----------------
  // items: [{name, bytes, format?}] → MIXPKG（文件 + 尾部清单）
  function buildMixpkg(items) {
    let off = 0;
    const meta = [];
    for (const it of items) {
      const bytes = it.bytes;
      meta.push({ name: it.name || "file", format: it.format || detectFormat(bytes), offset: off, length: bytes.length });
      off += bytes.length;
    }
    const footer = buildFooter(meta);
    const out = new Uint8Array(off + footer.length);
    let p = 0;
    for (const it of items) { out.set(it.bytes, p); p += it.bytes.length; }
    out.set(footer, p);
    return out;
  }

  // items: [{name, size}] → 分组索引；mode: each | count | size
  function planBatches(items, opts) {
    opts = opts || {};
    const n = items.length;
    const all = [];
    for (let i = 0; i < n; i++) all.push(i);
    if (opts.mode === "count") {
      const k = Math.max(1, Math.floor(opts.count || 1));
      const groups = [];
      for (let i = 0; i < all.length; i += k) groups.push(all.slice(i, i + k));
      return groups;
    }
    if (opts.mode === "size") {
      const max = Math.max(1, Math.floor(opts.maxBytes || 0));
      const groups = [];
      let cur = [], sum = 0;
      for (const i of all) {
        const s = Math.max(0, items[i].size || 0);
        if (cur.length && sum + s > max) { groups.push(cur); cur = []; sum = 0; }
        cur.push(i); sum += s;
      }
      if (cur.length) groups.push(cur);
      return groups;
    }
    return all.map(i => [i]);
  }

  function baseName(name) {
    const s = String(name == null ? "" : name);
    const i = s.lastIndexOf(".");
    return i > 0 ? s.slice(0, i) : s;
  }

  // 支持 {name} {n} {n:3} {count}
  function applyNameTemplate(tpl, ctx) {
    ctx = ctx || {};
    let s = String(tpl == null ? "" : tpl);
    s = s.replace(/\{name\}/gi, ctx.name == null ? "" : String(ctx.name));
    s = s.replace(/\{count\}/gi, ctx.count == null ? "" : String(ctx.count));
    s = s.replace(/\{n:(\d+)\}/gi, (m, d) => String(ctx.n == null ? "" : ctx.n).padStart(parseInt(d, 10), "0"));
    s = s.replace(/\{n\}/gi, ctx.n == null ? "" : String(ctx.n));
    return s;
  }

  function sanitizeFileName(name) {
    let s = String(name == null ? "" : name).replace(/[\\/:*?"<>|\x00-\x1F]/g, "_").replace(/[. ]+$/, "").trim();
    return s || "file";
  }

  // 重名自动加 (1)(2)…；used 使用小写键，兼容 Windows 不区分大小写
  function uniqueName(name, used) {
    const orig = sanitizeFileName(name);
    const key = orig.toLowerCase();
    if (!used.has(key)) { used.add(key); return orig; }
    const m = /^(.*?)(\.[^.]*)?$/.exec(orig);
    const base = m[1] || orig, ext = m[2] || "";
    for (let i = 1; i < 100000; i++) {
      const cand = base + " (" + i + ")" + ext;
      const k = cand.toLowerCase();
      if (!used.has(k)) { used.add(k); return cand; }
    }
    return orig;
  }

  function _replaceLiteral(s, find, rep, caseSensitive) {
    if (!find) return s;
    if (caseSensitive) return s.split(find).join(rep);
    const esc = find.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
    return s.replace(new RegExp(esc, "gi"), rep);
  }

  // 重命名规则只作用于主文件名，扩展名保留。
  // 顺序：查找替换 → 大小写 → 空格转 _ → 序号 → 前缀 → 后缀
  function applyRenameRules(name, rules, index) {
    rules = rules || {};
    const full = String(name == null ? "" : name);
    const dot = full.lastIndexOf(".");
    const base = dot > 0 ? full.slice(0, dot) : full;
    const ext = dot > 0 ? full.slice(dot) : "";
    let s = base;
    const find = rules.find == null ? "" : String(rules.find);
    const rep = rules.replace == null ? "" : String(rules.replace);
    if (find) {
      if (rules.regex) {
        let re;
        try { re = new RegExp(find, rules.caseSensitive ? "g" : "gi"); }
        catch (e) { throw new Error("正则无效：" + (e && e.message ? e.message : e)); }
        s = s.replace(re, rep);
      } else {
        s = _replaceLiteral(s, find, rep, !!rules.caseSensitive);
      }
    }
    if (rules.case === "lower") s = s.toLowerCase();
    else if (rules.case === "upper") s = s.toUpperCase();
    if (rules.spaces) s = s.replace(/\s+/g, "_");
    if (rules.sequence) {
      const start = Number.isFinite(rules.start) ? rules.start : 1;
      const pad = Math.max(1, Math.min(10, Math.floor(rules.pad || 3)));
      const num = String(start + (index || 0)).padStart(pad, "0");
      const sep = rules.sep == null ? "_" : String(rules.sep);
      s = rules.seqPos === "prefix" ? num + sep + s : s + sep + num;
    }
    if (rules.prefix) s = String(rules.prefix) + s;
    if (rules.suffix) s = s + String(rules.suffix);
    return s + ext;
  }

  // ---------------- 外层加密容器（AES-256-GCM + PBKDF2-SHA256） ----------------
  // 与内部 zip/7z 密码完全无关；加密后开头是专用魔数，外部解压软件认不出。
  // 容器布局：
  //   MAGIC(16) ver(1) kdf(1) iter(4) saltLen(1) salt ivLen(1) iv ctLen(4) ciphertext
  // MAGIC..ctLen 作为 AES-GCM 的附加认证数据(AAD)。
  const MIXENC_MAGIC = new Uint8Array([0x89, 0x4D, 0x49, 0x58, 0x45, 0x4E, 0x43, 0x0D, 0x0A, 0x1A, 0x0A, 0x00, 0x01, 0x00, 0x00, 0x00]);
  const ENC_ITERATIONS = 600000;   // 新文件默认迭代次数（对齐 OWASP 建议的 60 万级）
  const ENC_ITER_MIN = 100000;     // 解密时允许的迭代数范围，避免恶意文件用超大/超小值
  const ENC_ITER_MAX = 2000000;
  const ENC_SALT_LEN = 16;
  const ENC_IV_LEN = 12;

  function isEncryptedContainer(b) {
    if (!b || b.length < MIXENC_MAGIC.length) return false;
    for (let i = 0; i < MIXENC_MAGIC.length; i++) if (b[i] !== MIXENC_MAGIC[i]) return false;
    return true;
  }
  function _encCrypto() {
    if (typeof crypto !== "undefined" && crypto && crypto.subtle && crypto.getRandomValues) return crypto;
    return null;
  }
  function _writeU32(b, o, v) { b[o] = v & 0xFF; b[o + 1] = (v >>> 8) & 0xFF; b[o + 2] = (v >>> 16) & 0xFF; b[o + 3] = (v >>> 24) & 0xFF; }
  async function _deriveKey(c, password, salt, iterations) {
    const pwKey = await c.subtle.importKey("raw", utf8Encode(password), "PBKDF2", false, ["deriveKey"]);
    return c.subtle.deriveKey({ name: "PBKDF2", salt, iterations, hash: "SHA-256" }, pwKey, { name: "AES-GCM", length: 256 }, false, ["encrypt", "decrypt"]);
  }
  function _encHeader(iterations, salt, iv, ctLen) {
    const b = new Uint8Array(MIXENC_MAGIC.length + 1 + 1 + 4 + 1 + salt.length + 1 + iv.length + 4);
    let p = 0;
    b.set(MIXENC_MAGIC, p); p += MIXENC_MAGIC.length;
    b[p++] = 1; b[p++] = 1; // version, kdf(PBKDF2-SHA256)
    _writeU32(b, p, iterations); p += 4;
    b[p++] = salt.length; b.set(salt, p); p += salt.length;
    b[p++] = iv.length; b.set(iv, p); p += iv.length;
    _writeU32(b, p, ctLen); p += 4;
    return b;
  }
  async function encryptContainer(plain, password) {
    const c = _encCrypto();
    if (!c) throw new Error("当前环境不支持加密，请用新版 Chrome / Edge 打开");
    if (!password) throw new Error("请先填写打开密码");
    if (!plain || typeof plain.length !== "number" || plain.length + 16 > 0xFFFFFFFF) throw new Error("内容过大，无法加密");
    const salt = new Uint8Array(ENC_SALT_LEN); c.getRandomValues(salt);
    const iv = new Uint8Array(ENC_IV_LEN); c.getRandomValues(iv);
    const ctLen = plain.length + 16; // GCM 认证标签 16 字节
    const header = _encHeader(ENC_ITERATIONS, salt, iv, ctLen);
    const key = await _deriveKey(c, password, salt, ENC_ITERATIONS);
    const ct = new Uint8Array(await c.subtle.encrypt({ name: "AES-GCM", iv, additionalData: header, tagLength: 128 }, key, plain));
    const out = new Uint8Array(header.length + ct.length);
    out.set(header, 0);
    out.set(ct, header.length);
    return out;
  }
  async function decryptContainer(container, password) {
    const c = _encCrypto();
    if (!c) throw new Error("当前环境不支持解密，请用新版 Chrome / Edge 打开");
    const b = container;
    if (!isEncryptedContainer(b)) throw new Error("这不是加密的合并文件");
    if (b.length < MIXENC_MAGIC.length + 1 + 1 + 4 + 1 + 1 + 4) throw new Error("加密文件已损坏或不完整");
    let p = MIXENC_MAGIC.length;
    const ver = b[p++], kdf = b[p++];
    const iterations = u32(b, p); p += 4;
    const saltLen = b[p++]; if (p + saltLen > b.length) throw new Error("加密文件已损坏"); const salt = b.subarray(p, p + saltLen); p += saltLen;
    const ivLen = b[p++]; if (p + ivLen > b.length) throw new Error("加密文件已损坏"); const iv = b.subarray(p, p + ivLen); p += ivLen;
    const ctLen = u32(b, p); p += 4;
    const ctStart = p;
    if (ver !== 1 || kdf !== 1) throw new Error("不支持的加密版本");
    if (iterations < ENC_ITER_MIN || iterations > ENC_ITER_MAX) throw new Error("加密文件参数异常（KDF 迭代数越界）");
    if (saltLen < 8 || saltLen > 64 || ivLen < 8 || ivLen > 32) throw new Error("加密文件参数异常（盐或 IV 长度异常）");
    if (ctLen < 16) throw new Error("加密文件已损坏或不完整");
    if (ctStart + ctLen !== b.length) throw new Error("加密文件已被篡改（长度不符或尾部被追加了数据）");
    const ct = b.subarray(ctStart, ctStart + ctLen);
    const aad = b.subarray(0, ctStart);
    const key = await _deriveKey(c, password, salt, iterations);
    try {
      const pt = await c.subtle.decrypt({ name: "AES-GCM", iv, additionalData: aad, tagLength: 128 }, key, ct);
      return new Uint8Array(pt);
    } catch (e) {
      throw new Error("打开密码不正确");
    }
  }

  return {
    u16, u32, u64, crc32, XXH32,
    is7zAt, sevenZipLength,
    isRar4At, isRar5At, isRarAt, rar4Length, rar5Length, rarLength,
    isZipLocalAt, zipInfo,
    parseFrameHeader, isSkippableAt, isLz4StartAt, skipLz4, lz4Decode,
    probeAt, findNextStart, analyze, detectPayloadType,
    MIX_MAGIC, utf8Encode, utf8Decode, buildFooter, readManifest, detectFormat,
    buildMixpkg, planBatches, baseName, applyNameTemplate, sanitizeFileName, uniqueName,
    applyRenameRules,
    looksText, guessExtension,
    MIXENC_MAGIC, isEncryptedContainer, encryptContainer, decryptContainer
  };
});

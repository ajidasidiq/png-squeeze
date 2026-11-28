// A from-scratch DEFLATE encoder in the manner of zopfli: hash-chain match
// finding over the whole stream, optimal parsing by dynamic programming over
// the length-code boundaries, and one dynamic-Huffman block per chunk of
// input, with a second parse under the dynamic costs. Written for this
// entry; no code is taken from any existing compressor.
//
// Input: raw filtered bytes. Output: a complete zlib stream.
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
// The longest length each length symbol stands for (its code's top length).
const LEN_TOP = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
// Length symbol of a length, and the extra-bits value.
function lenSymOf(len) {
  let lo = 0;
  let hi = 28;
  while (lo < hi) {
    const mid = (lo + hi + 1) >> 1;
    if (LEN_BASE[mid] <= len) lo = mid;
    else hi = mid - 1;
  }
  return lo;
}
function distSymOf(dist) {
  let lo = 0;
  let hi = 29;
  while (lo < hi) {
    const mid = (lo + hi + 1) >> 1;
    if (DIST_BASE[mid] <= dist) lo = mid;
    else hi = mid - 1;
  }
  return lo;
}

const MAX_MATCH = 258;
const MIN_MATCH = 3;
const WINDOW = 32768;
const HASH_BITS = 16;
const HASH_SIZE = 1 << HASH_BITS;
const HASH_MASK = HASH_SIZE - 1;
const MAX_CHAIN = 128;
const BLOCK = 262144;

function adler32(data) {
  let a = 1;
  let b = 0;
  for (let i = 0; i < data.length; ) {
    const end = Math.min(data.length, i + 5552);
    for (; i < end; i++) {
      a += data[i];
      b += a;
    }
    a %= 65521;
    b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

// ---- Huffman: lengths from frequencies, limited to maxBits (zlib's overflow fix) ----
function huffmanLengths(freq, maxBits) {
  const n = freq.length;
  const lengths = new Uint8Array(n);
  // Symbols with work to do.
  let count = 0;
  for (let i = 0; i < n; i++) if (freq[i] > 0) count++;
  if (count === 0) return lengths;
  if (count === 1) {
    for (let i = 0; i < n; i++) if (freq[i] > 0) lengths[i] = 1;
    return lengths;
  }
  // Heap of [freq, id]; leaves are symbol ids, inner nodes are n + k.
  const heapF = [];
  const heapId = [];
  const heapDepth = [];
  const push = (f, id, d) => {
    heapF.push(f);
    heapId.push(id);
    heapDepth.push(d);
    let i = heapF.length - 1;
    while (i > 0) {
      const p = (i - 1) >> 1;
      if (heapF[p] <= heapF[i]) break;
      [heapF[p], heapF[i]] = [heapF[i], heapF[p]];
      [heapId[p], heapId[i]] = [heapId[i], heapId[p]];
      [heapDepth[p], heapDepth[i]] = [heapDepth[i], heapDepth[p]];
      i = p;
    }
  };
  const pop = () => {
    const f = heapF[0];
    const id = heapId[0];
    const d = heapDepth[0];
    const lf = heapF.pop();
    const li = heapId.pop();
    const ld = heapDepth.pop();
    if (heapF.length > 0) {
      heapF[0] = lf;
      heapId[0] = li;
      heapDepth[0] = ld;
      let i = 0;
      for (;;) {
        const l = i * 2 + 1;
        const r = l + 1;
        let m = i;
        if (l < heapF.length && heapF[l] < heapF[m]) m = l;
        if (r < heapF.length && heapF[r] < heapF[m]) m = r;
        if (m === i) break;
        [heapF[m], heapF[i]] = [heapF[i], heapF[m]];
        [heapId[m], heapId[i]] = [heapId[i], heapId[m]];
        [heapDepth[m], heapDepth[i]] = [heapDepth[i], heapDepth[m]];
        i = m;
      }
    }
    return [f, id, d];
  };
  for (let i = 0; i < n; i++) if (freq[i] > 0) push(freq[i], i, 0);
  // Merge until one tree; track each leaf's depth via a depth array on nodes.
  const nodeDepth = new Int16Array(2 * n);
  const parentOf = new Int32Array(2 * n).fill(-1);
  let next = n;
  const depths = new Int16Array(n);
  while (heapF.length > 1) {
    const [f1, id1, d1] = pop();
    const [f2, id2, d2] = pop();
    const nd = Math.max(d1, d2) + 1;
    nodeDepth[next] = nd;
    // Record depths: walk is avoided by storing per-node child lists; instead
    // keep a parent pointer and recompute at the end.
    parentOf[id1] = next;
    parentOf[id2] = next;
    push(f1 + f2, next, nd);
    next++;
  }
  // Depths from parent pointers.
  // NOTE: parentOf was filled during merging above; recompute depths now.
  for (let i = 0; i < n; i++) {
    if (freq[i] === 0) continue;
    let d = 0;
    let p = i;
    while (parentOf[p] !== -1) {
      d++;
      p = parentOf[p];
    }
    depths[i] = d;
  }
  // Count lengths, cap at maxBits with the overflow fix.
  const blCount = new Int32Array(maxBits + 1);
  let overflow = 0;
  for (let i = 0; i < n; i++) {
    const d = depths[i];
    if (d === 0) continue;
    if (d > maxBits) {
      overflow++;
      blCount[maxBits]++;
    } else blCount[d]++;
  }
  if (overflow > 0) {
    do {
      let m = maxBits - 1;
      while (blCount[m] === 0) m--;
      blCount[m]--;
      blCount[m + 1] += 2;
      blCount[maxBits]--;
      overflow -= 2;
    } while (overflow > 0);
    // Reassign lengths from blCount, shortest to the most frequent.
    const order = [];
    for (let i = 0; i < n; i++) if (freq[i] > 0) order.push(i);
    order.sort((a, b) => freq[b] - freq[a] || a - b);
    let k = 0;
    for (let len = 1; len <= maxBits; len++) {
      for (let j = 0; j < blCount[len]; j++) lengths[order[k++]] = len;
    }
    return lengths;
  }
  for (let i = 0; i < n; i++) lengths[i] = depths[i];
  return lengths;
}

// Canonical codes from lengths; returns {codes, rev} where rev holds the
// bit-reversed code for LSB-first emission.
function canonicalCodes(lengths) {
  const maxLen = Math.max(0, ...lengths);
  const blCount = new Int32Array(maxLen + 1);
  for (const l of lengths) if (l > 0) blCount[l]++;
  const nextCode = new Int32Array(maxLen + 1);
  let code = 0;
  for (let bits = 1; bits <= maxLen; bits++) {
    code = (code + blCount[bits - 1]) << 1;
    nextCode[bits] = code;
  }
  const codes = new Uint32Array(lengths.length);
  const rev = new Uint32Array(lengths.length);
  for (let i = 0; i < lengths.length; i++) {
    const l = lengths[i];
    if (l === 0) continue;
    const c = nextCode[l]++;
    codes[i] = c;
    let r = 0;
    for (let k = 0; k < l; k++) r = (r << 1) | ((c >> k) & 1);
    rev[i] = r;
  }
  return { codes, rev };
}

// ---- Bit writer (LSB-first packing) ----
class BitWriter {
  constructor() {
    this.bytes = [];
    this.buf = 0;
    this.cnt = 0;
  }
  writeBits(value, count) {
    this.buf |= (value & ((1 << count) - 1)) << this.cnt;
    this.cnt += count;
    while (this.cnt >= 8) {
      this.bytes.push(this.buf & 0xff);
      this.buf >>>= 8;
      this.cnt -= 8;
    }
  }
  writeCode(revCode, len) {
    this.writeBits(revCode, len);
  }
  align() {
    if (this.cnt > 0) {
      this.bytes.push(this.buf & 0xff);
      this.buf = 0;
      this.cnt = 0;
    }
  }
  toUint8() {
    return Uint8Array.from(this.bytes);
  }
}

// ---- Match finding: longest match + distance per position ----
// Runs of one repeated byte are found by a backward pass (a run match at
// distance 1 is near-always the best use of a run), and the chain walk
// stops early once a good match is in hand.
function findMatches(data) {
  const n = data.length;
  const lenArr = new Uint16Array(n);
  const distArr = new Uint16Array(n);
  const nearLenArr = new Uint16Array(n);
  const nearDistArr = new Uint16Array(n);
  // runFrom[i]: how many equal bytes start at i, capped at MAX_MATCH.
  const runFrom = new Uint16Array(n);
  {
    let run = 0;
    for (let i = n - 1; i >= 0; i--) {
      run = i + 1 < n && data[i] === data[i + 1] ? Math.min(MAX_MATCH, run + 1) : 1;
      runFrom[i] = run;
    }
  }
  const head = new Int32Array(HASH_SIZE).fill(-1);
  const prev = new Int32Array(n);
  const maxLenAt = (i) => Math.min(MAX_MATCH, n - i);
  for (let i = 0; i < n; i++) {
    if (i + MIN_MATCH > n) {
      prev[i] = -1;
      continue;
    }
    const h = (Math.imul((data[i] << 16) | (data[i + 1] << 8) | data[i + 2], 2654435761) >>> (32 - HASH_BITS)) & HASH_MASK;
    const maxLen = maxLenAt(i);
    let bestLen = 0;
    let bestDist = 0;
    let nearLen = 0;
    let nearDist = 0;
    // Seed with the run match at distance 1 when one starts here.
    if (i > 0 && data[i - 1] === data[i] && runFrom[i] >= 3) {
      bestLen = Math.min(runFrom[i], maxLen);
      bestDist = 1;
      nearLen = bestLen;
      nearDist = 1;
    }
    if (bestLen < maxLen) {
      let cand = head[h];
      let chain = 0;
      while (cand !== -1 && chain < MAX_CHAIN && i - cand <= WINDOW) {
        chain++;
        // Measure this candidate once; use it for both the longest and the
        // nearest match. The nearest match is the most recent candidate with
        // a match, so only the first few candidates can supply it.
        let len = -1;
        if (data[cand + bestLen] === data[i + bestLen]) {
          len = 0;
          while (len < maxLen && data[cand + len] === data[i + len]) len++;
          if (len > bestLen) {
            bestLen = len;
            bestDist = i - cand;
            if (len === maxLen) break;
            if (len >= 128) break;
          }
        }
        if (nearLen === 0 && chain <= 8) {
          if (len < 0) {
            if (data[cand] !== data[i]) {
              cand = prev[cand];
              continue;
            }
            len = 0;
            while (len < maxLen && data[cand + len] === data[i + len]) len++;
          }
          if (len >= MIN_MATCH) {
            nearLen = len;
            nearDist = i - cand;
          }
        }
        cand = prev[cand];
      }
    }
    lenArr[i] = bestLen;
    distArr[i] = bestDist;
    nearLenArr[i] = nearLen;
    nearDistArr[i] = nearDist;
    prev[i] = head[h];
    head[h] = i;
  }
  return { lenArr, distArr, nearLenArr, nearDistArr };
}

// ---- Optimal parse of one block ----
// litCost[sym], lenCost[len], distCost[dist] are bit costs (floats ok).
// Returns {tokens: Int32Array-ish, litFreq, distFreq} where tokens are
// >=0 literal bytes, or -(len) with a parallel dist array for matches.
function parseBlock(data, start, end, lenArr, distArr, nearLenArr, nearDistArr, litCost, lenCost, distCost) {
  const m = end - start;
  const cost = new Float64Array(m + 1).fill(Infinity);
  const choiceLen = new Int16Array(m + 1);
  const choiceDist = new Int32Array(m + 1);
  cost[0] = 0;
  for (let i = 0; i < m; i++) {
    const ci = cost[i];
    if (ci === Infinity) continue;
    const pos = start + i;
    // Literal.
    const lc = ci + litCost[data[pos]];
    if (lc < cost[i + 1]) {
      cost[i + 1] = lc;
      choiceLen[i + 1] = 0;
    }
    // Consider both the longest match and the nearest match.
    for (let cand = 0; cand < 2; cand++) {
      const ml = Math.min(cand === 0 ? lenArr[pos] : nearLenArr[pos], end - pos);
      if (ml < MIN_MATCH) continue;
      const dist = cand === 0 ? distArr[pos] : nearDistArr[pos];
      const dc = distCost[dist];
      // Candidate lengths: each length code's top length, plus the longest.
      let prevTop = 0;
      for (let s = 0; s < 29; s++) {
        const top = LEN_TOP[s];
        if (top > ml) break;
        if (top === prevTop) continue;
        prevTop = top;
        const c = ci + lenCost[top] + dc;
        if (c < cost[i + top]) {
          cost[i + top] = c;
          choiceLen[i + top] = top;
          choiceDist[i + top] = dist;
        }
      }
      if (ml !== prevTop) {
        const c = ci + lenCost[ml] + dc;
        if (c < cost[i + ml]) {
          cost[i + ml] = c;
          choiceLen[i + ml] = ml;
          choiceDist[i + ml] = dist;
        }
      }
    }
  }
  // Backtrack.
  const toks = [];
  const dists = [];
  let j = m;
  while (j > 0) {
    const L = choiceLen[j];
    if (L === 0) {
      toks.push(data[start + j - 1]);
      dists.push(0);
      j--;
    } else {
      toks.push(-L);
      dists.push(choiceDist[j]);
      j -= L;
    }
  }
  toks.reverse();
  dists.reverse();
  return { toks, dists };
}

function freqOfParse(toks, dists) {
  const litFreq = new Int32Array(286);
  const distFreq = new Int32Array(30);
  for (let k = 0; k < toks.length; k++) {
    const t = toks[k];
    if (t >= 0) litFreq[t]++;
    else {
      litFreq[257 + lenSymOf(-t)]++;
      distFreq[distSymOf(dists[k])]++;
    }
  }
  litFreq[256]++; // end of block
  return { litFreq, distFreq };
}

// Fixed-Huffman bit costs.
function fixedCosts() {
  const litCost = new Float64Array(286);
  for (let i = 0; i < 288; i++) litCost[i] = i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8;
  const lenCost = new Float64Array(MAX_MATCH + 1);
  for (let len = MIN_MATCH; len <= MAX_MATCH; len++) {
    const s = lenSymOf(len);
    lenCost[len] = litCost[257 + s] + LEN_EXTRA[s];
  }
  const distCost = new Float64Array(WINDOW + 1);
  for (let d = 1; d <= WINDOW; d++) distCost[d] = 5 + DIST_EXTRA[distSymOf(d)];
  return { litCost, lenCost, distCost };
}

function dynamicCosts(litLengths, distLengths) {
  const litCost = new Float64Array(286);
  for (let i = 0; i < 286; i++) litCost[i] = litLengths[i] === 0 ? 30 : litLengths[i];
  litCost[256] = litLengths[256] === 0 ? 30 : litLengths[256];
  const lenCost = new Float64Array(MAX_MATCH + 1);
  for (let len = MIN_MATCH; len <= MAX_MATCH; len++) {
    const s = lenSymOf(len);
    lenCost[len] = litCost[257 + s] + LEN_EXTRA[s];
  }
  const distCost = new Float64Array(WINDOW + 1);
  for (let d = 1; d <= WINDOW; d++) {
    const s = distSymOf(d);
    distCost[d] = (distLengths[s] === 0 ? 30 : distLengths[s]) + DIST_EXTRA[s];
  }
  return { litCost, lenCost, distCost };
}

// Emit one block (dynamic Huffman) into the writer.
const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

function emitDynamicBlock(w, isLast, toks, dists, litLengths, distLengths) {
  const lit = canonicalCodes(litLengths);
  const dist = canonicalCodes(distLengths);
  // Trim trailing zero-length codes.
  let hlit = 286;
  while (hlit > 257 && litLengths[hlit - 1] === 0) hlit--;
  let hdist = 30;
  while (hdist > 1 && distLengths[hdist - 1] === 0) hdist--;
  // RLE the combined lengths.
  const seq = new Uint8Array(hlit + hdist);
  seq.set(litLengths.subarray(0, hlit), 0);
  seq.set(distLengths.subarray(0, hdist), hlit);
  const clFreq = new Int32Array(19);
  const rle = [];
  for (let i = 0; i < seq.length; ) {
    const v = seq[i];
    if (v === 0) {
      let run = 0;
      while (i + run < seq.length && seq[i + run] === 0 && run < 138) run++;
      if (run >= 11) {
        const take = Math.min(run, 138);
        rle.push([18, take]);
        clFreq[18]++;
        i += take;
      } else if (run >= 3) {
        const take = Math.min(run, 10);
        rle.push([17, take]);
        clFreq[17]++;
        i += take;
      } else {
        for (let k = 0; k < run; k++) {
          rle.push([0, 0]);
          clFreq[0]++;
        }
        i += run;
      }
    } else {
      rle.push([v, 0]);
      clFreq[v]++;
      i++;
      let run = 0;
      while (i + run < seq.length && seq[i + run] === v && run < 5) run++;
      if (run >= 3) {
        const take = Math.min(run, 6);
        rle.push([16, take]);
        clFreq[16]++;
        i += take;
      }
    }
  }
  const clLengths = huffmanLengths(clFreq, 7);
  const cl = canonicalCodes(clLengths);
  let hclen = 19;
  while (hclen > 4 && clLengths[CL_ORDER[hclen - 1]] === 0) hclen--;
  w.writeBits(isLast ? 1 : 0, 1);
  w.writeBits(2, 2); // dynamic
  w.writeBits(hlit - 257, 5);
  w.writeBits(hdist - 1, 5);
  w.writeBits(hclen - 4, 4);
  for (let k = 0; k < hclen; k++) w.writeBits(clLengths[CL_ORDER[k]], 3);
  for (const [sym, extra] of rle) {
    w.writeCode(cl.rev[sym], clLengths[sym]);
    if (sym === 16) w.writeBits(extra - 3, 2);
    else if (sym === 17) w.writeBits(extra - 3, 3);
    else if (sym === 18) w.writeBits(extra - 11, 7);
  }
  for (let k = 0; k < toks.length; k++) {
    const t = toks[k];
    if (t >= 0) {
      w.writeCode(lit.rev[t], litLengths[t]);
    } else {
      const len = -t;
      const ls = lenSymOf(len);
      w.writeCode(lit.rev[257 + ls], litLengths[257 + ls]);
      if (LEN_EXTRA[ls] > 0) w.writeBits(len - LEN_BASE[ls], LEN_EXTRA[ls]);
      const d = dists[k];
      const ds = distSymOf(d);
      w.writeCode(dist.rev[ds], distLengths[ds]);
      if (DIST_EXTRA[ds] > 0) w.writeBits(d - DIST_BASE[ds], DIST_EXTRA[ds]);
    }
  }
  w.writeCode(lit.rev[256], litLengths[256]);
}

function emitFixedBlock(w, isLast, toks, dists) {
  const litLengths = new Uint8Array(288);
  for (let i = 0; i < 144; i++) litLengths[i] = 8;
  for (let i = 144; i < 256; i++) litLengths[i] = 9;
  for (let i = 256; i < 280; i++) litLengths[i] = 7;
  for (let i = 280; i < 288; i++) litLengths[i] = 8;
  const distLengths = new Uint8Array(32).fill(5);
  const lit = canonicalCodes(litLengths);
  const dist = canonicalCodes(distLengths);
  w.writeBits(isLast ? 1 : 0, 1);
  w.writeBits(1, 2); // fixed
  for (let k = 0; k < toks.length; k++) {
    const t = toks[k];
    if (t >= 0) {
      w.writeCode(lit.rev[t], litLengths[t]);
    } else {
      const len = -t;
      const ls = lenSymOf(len);
      w.writeCode(lit.rev[257 + ls], litLengths[257 + ls]);
      if (LEN_EXTRA[ls] > 0) w.writeBits(len - LEN_BASE[ls], LEN_EXTRA[ls]);
      const d = dists[k];
      const ds = distSymOf(d);
      w.writeCode(dist.rev[ds], 5);
      if (DIST_EXTRA[ds] > 0) w.writeBits(d - DIST_BASE[ds], DIST_EXTRA[ds]);
    }
  }
  w.writeCode(lit.rev[256], 7);
}

// Estimate a dynamic block's size in bits (header + data), for fixed-vs-dynamic.
function estimateDynamicBits(toks, dists, litLengths, distLengths) {
  let bits = 0;
  for (let k = 0; k < toks.length; k++) {
    const t = toks[k];
    if (t >= 0) bits += litLengths[t];
    else {
      const ls = lenSymOf(-t);
      bits += litLengths[257 + ls] + LEN_EXTRA[ls];
      const ds = distSymOf(dists[k]);
      bits += distLengths[ds] + DIST_EXTRA[ds];
    }
  }
  bits += litLengths[256];
  return bits;
}

/** The zlib stream of `data`, optimal-parsed per block. */
function deflateOptimal(data) {
  const n = data.length;
  const { lenArr, distArr, nearLenArr, nearDistArr } = findMatches(data);
  const w = new BitWriter();
  const fixed = fixedCosts();
  const nBlocks = Math.max(1, Math.ceil(n / BLOCK));
  for (let b = 0; b < nBlocks; b++) {
    const start = b * BLOCK;
    const end = Math.min(n, start + BLOCK);
    const isLast = b === nBlocks - 1;
    // Pass 1: optimal parse under fixed costs.
    let { toks, dists } = parseBlock(data, start, end, lenArr, distArr, nearLenArr, nearDistArr, fixed.litCost, fixed.lenCost, fixed.distCost);
    let { litFreq, distFreq } = freqOfParse(toks, dists);
    // Pass 2: optimal parse under the dynamic costs of pass 1's frequencies.
    let litLengths = huffmanLengths(litFreq, 15);
    let distLengths = huffmanLengths(distFreq, 15);
    const dyn = dynamicCosts(litLengths, distLengths);
    const p2 = parseBlock(data, start, end, lenArr, distArr, nearLenArr, nearDistArr, dyn.litCost, dyn.lenCost, dyn.distCost);
    const f2 = freqOfParse(p2.toks, p2.dists);
    const litLengths2 = huffmanLengths(f2.litFreq, 15);
    const distLengths2 = huffmanLengths(f2.distFreq, 15);
    // Keep whichever parse is smaller under its own Huffman table.
    const bits1 = estimateDynamicBits(toks, dists, litLengths, distLengths);
    const bits2 = estimateDynamicBits(p2.toks, p2.dists, litLengths2, distLengths2);
    if (bits2 <= bits1) {
      toks = p2.toks;
      dists = p2.dists;
      litLengths = litLengths2;
      distLengths = distLengths2;
    }
    // Dynamic vs fixed for this block.
    const dynBits = estimateDynamicBits(toks, dists, litLengths, distLengths) + 200;
    let fixedBits = 0;
    for (let k = 0; k < toks.length; k++) {
      const t = toks[k];
      if (t >= 0) fixedBits += t < 144 ? 8 : t < 256 ? 9 : 7;
      else {
        const ls = lenSymOf(-t);
        fixedBits += (257 + ls < 280 ? 7 : 8) + LEN_EXTRA[ls] + 5 + DIST_EXTRA[distSymOf(dists[k])];
      }
    }
    fixedBits += 7;
    if (dynBits < fixedBits) emitDynamicBlock(w, isLast, toks, dists, litLengths, distLengths);
    else emitFixedBlock(w, isLast, toks, dists);
  }
  w.align();
  const body = w.toUint8();
  const out = new Uint8Array(2 + body.length + 4);
  out[0] = 0x78;
  out[1] = 0xda;
  out.set(body, 2);
  const v = new DataView(out.buffer);
  v.setUint32(2 + body.length, adler32(data));
  return out;
}

// ---------- Entry: screen forms, write the winner ----------
// png-squeeze: lossless PNG re-encoder for 1280x720 RGBA screenshots.
// Strategy: decode the stored PNG, reduce the colour form (palette / grey /
// grey+alpha / RGB / RGBA, with a tRNS key when the image has a single
// transparent value), pick per-row PNG filters (fixed, minimum-sum,
// fewest-distinct-pairs, and per-row brute force weighed by zlib), screen
// every candidate at zlib level 6 and write the winner at level 9.
// Deterministic: all choices are fixed amounts of work, no clock reads.
import { deflateSync, inflateSync, constants } from 'node:zlib';
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const IN_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// ---------- CRC-32 (PNG) ----------
const CRC_TAB = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = (c & 1) !== 0 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();

function crc32(buf, start, end) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TAB[(c ^ buf[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

function chunkBytes(type, data) {
  const out = new Uint8Array(12 + data.length);
  const v = new DataView(out.buffer);
  v.setUint32(0, data.length);
  for (let i = 0; i < 4; i++) out[4 + i] = type.charCodeAt(i);
  out.set(data, 8);
  v.setUint32(8 + data.length, crc32(out, 4, 8 + data.length));
  return out;
}

function pngOf(chunks) {
  let size = 8;
  for (const c of chunks) size += c.length;
  const out = new Uint8Array(size);
  out.set([137, 80, 78, 71, 13, 10, 26, 10], 0);
  let at = 8;
  for (const c of chunks) {
    out.set(c, at);
    at += c.length;
  }
  return out;
}

function ihdrOf(w, h, ct) {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, w);
  v.setUint32(4, h);
  d[8] = 8;
  d[9] = ct;
  return d;
}

// ---------- PNG decode (bit depth 8, non-interlaced) ----------
const CHANS = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };

function paethPredict(a, b, c) {
  const p = a + b - c;
  const pa = Math.abs(p - a);
  const pb = Math.abs(p - b);
  const pc = Math.abs(p - c);
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}

function decodePng(bytes) {
  let p = 8;
  let w = 0;
  let h = 0;
  let ct = 6;
  let plte = null;
  let trns = null;
  const idat = [];
  while (p < bytes.length) {
    const v = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
    const len = v.getUint32(p);
    const type = String.fromCharCode(bytes[p + 4], bytes[p + 5], bytes[p + 6], bytes[p + 7]);
    const data = bytes.subarray(p + 8, p + 8 + len);
    if (type === 'IHDR') {
      w = v.getUint32(p + 8);
      h = v.getUint32(p + 12);
      ct = data[9];
    } else if (type === 'PLTE') {
      plte = data;
    } else if (type === 'tRNS') {
      trns = data;
    } else if (type === 'IDAT') {
      idat.push(data);
    } else if (type === 'IEND') {
      break;
    }
    p += 12 + len;
  }
  const total = idat.reduce((a, b) => a + b.length, 0);
  const stream = new Uint8Array(total);
  let at = 0;
  for (const d of idat) {
    stream.set(d, at);
    at += d.length;
  }
  const raw = inflateSync(stream);
  const bpp = CHANS[ct];
  const stride = w * bpp;
  const samples = new Uint8Array(h * stride);
  let src = 0;
  for (let y = 0; y < h; y++) {
    const f = raw[src++];
    const row = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    for (let x = 0; x < stride; x++) {
      const a = x >= bpp ? row[x - bpp] : 0;
      const b = prev === null ? 0 : prev[x];
      const c = prev === null || x < bpp ? 0 : prev[x - bpp];
      let pred = 0;
      if (f === 1) pred = a;
      else if (f === 2) pred = b;
      else if (f === 3) pred = (a + b) >> 1;
      else if (f === 4) pred = paethPredict(a, b, c);
      row[x] = (raw[src++] + pred) & 0xff;
    }
  }
  // Expand to RGBA.
  const rgba = new Uint8Array(w * h * 4);
  if (ct === 6) {
    rgba.set(samples);
  } else if (ct === 2) {
    for (let i = 0, s = 0, d = 0; i < w * h; i++, s += 3, d += 4) {
      rgba[d] = samples[s];
      rgba[d + 1] = samples[s + 1];
      rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = 255;
    }
  } else if (ct === 0) {
    for (let i = 0, d = 0; i < w * h; i++, d += 4) {
      const g = samples[i];
      rgba[d] = g;
      rgba[d + 1] = g;
      rgba[d + 2] = g;
      rgba[d + 3] = 255;
    }
  } else if (ct === 4) {
    for (let i = 0, s = 0, d = 0; i < w * h; i++, s += 2, d += 4) {
      const g = samples[s];
      rgba[d] = g;
      rgba[d + 1] = g;
      rgba[d + 2] = g;
      rgba[d + 3] = samples[s + 1];
    }
  } else if (ct === 3) {
    for (let i = 0, d = 0; i < w * h; i++, d += 4) {
      const idx = samples[i];
      rgba[d] = plte[idx * 3];
      rgba[d + 1] = plte[idx * 3 + 1];
      rgba[d + 2] = plte[idx * 3 + 2];
      rgba[d + 3] = trns && idx < trns.length ? trns[idx] : 255;
    }
  }
  return { width: w, height: h, rgba };
}

// ---------- PNG row filters ----------
function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) {
    out.set(cur);
    return;
  }
  if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
    return;
  }
  if (type === 2) {
    if (prev === null) {
      out.set(cur);
      return;
    }
    for (let i = 0; i < n; i++) out[i] = cur[i] - prev[i];
    return;
  }
  if (type === 3) {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      out[i] = cur[i] - ((a + b) >> 1);
    }
    return;
  }
  // Paeth
  for (let i = 0; i < n; i++) {
    const a = i >= bpp ? cur[i - bpp] : 0;
    const b = prev === null ? 0 : prev[i];
    const c = prev === null || i < bpp ? 0 : prev[i - bpp];
    out[i] = cur[i] - paethPredict(a, b, c);
  }
}

// Sum of absolute values of the bytes read as signed (PNG spec 12.8 heuristic).
function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}

// ---------- Image analysis ----------
function analyse(rgba) {
  const n = rgba.length >>> 2;
  let opaque = true;
  let grey = true;
  const counts = new Map();
  let many = false;
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  for (let i = 0; i < n; i++) {
    const d = i * 4;
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = u32[i];
      const k = counts.get(c);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(c, 1);
      } else counts.set(c, k + 1);
    }
  }
  let colours = null;
  if (!many) {
    colours = [...counts.entries()].map(([word, count]) => {
      const b = new Uint8Array(Uint32Array.of(word).buffer);
      return { word, count, r: b[0], g: b[1], b: b[2], a: b[3] };
    });
  }
  return { opaque, grey, colours };
}

// The single fully-transparent value the image can key with tRNS, or null.
function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}

function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 3];
    } else {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 1];
      out[s + 2] = rgba[d + 2];
    }
  }
  return out;
}

function paletteForm(rgba, colours, order) {
  const lum = (c) => 299 * c.r + 587 * c.g + 114 * c.b;
  const entries = [...colours].sort((x, y) => {
    const ta = x.a === 255 ? 1 : 0;
    const tb = y.a === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.a !== y.a) return x.a - y.a;
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    return y.count - x.count || x.word - y.word;
  });
  const index = new Map(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.r;
    plte[i * 3 + 1] = c.g;
    plte[i * 3 + 2] = c.b;
    if (c.a !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.a);
  const n = rgba.length >>> 2;
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  const indices = new Uint8Array(n);
  for (let i = 0; i < n; i++) indices[i] = index.get(u32[i]);
  return { plte, trns, indices };
}

// Candidate forms for an image: {colourType, bpp, samples, plte, trns, filters}.
function formsOf(rgba) {
  const { opaque, grey, colours } = analyse(rgba);
  const forms = [];
  if (colours !== null) {
    for (const order of ['count', 'luminance']) {
      const p = paletteForm(rgba, colours, order);
      forms.push({
        colourType: 3,
        bpp: 1,
        samples: p.indices,
        plte: p.plte,
        trns: p.trns,
        filters: [0, 'minsum'],
      });
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct;
  let trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  forms.push({
    colourType: ct,
    bpp,
    samples: samplesOf(rgba, ct),
    plte: null,
    trns,
    filters: [0, 4, 'minsum', 'brute'],
  });
  return forms;
}

// ---------- Filtering ----------
const BRUTE_CONTEXT = 32768;
const BRUTE_LEVEL = 4;

function filteredData(samples, width, height, bpp, choice) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const trial = [];
  for (let t = 0; t < 5; t++) {
    const row = new Uint8Array(stride + 1);
    row[0] = t;
    trial.push(row);
  }
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    const before = raw.subarray(Math.max(0, at - BRUTE_CONTEXT), at);
    let type = 0;
    let best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      let cost;
      if (choice === 'minsum') {
        cost = signedSum(trial[t].subarray(1));
      } else if (choice === 'pairs') {
        stamp++;
        let n = 0;
        const row = trial[t].subarray(1);
        for (let i = 1; i < row.length; i++) {
          const pair = (row[i - 1] << 8) | row[i];
          if (seen[pair] !== stamp) {
            seen[pair] = stamp;
            n++;
          }
        }
        cost = n;
      } else {
        // brute: weigh the row by zlib at level 4, primed with the 32 KiB before it.
        cost = deflateSync(trial[t], { level: BRUTE_LEVEL, memLevel: 9, dictionary: before }).length;
      }
      if (cost < best) {
        best = cost;
        type = t;
      }
    }
    raw.set(trial[type], at);
  }
  return raw;
}

// ---------- Compression ----------
const SCREEN = { level: 6, memLevel: 8, strategy: constants.Z_DEFAULT_STRATEGY };

function chunkOverhead(form) {
  return (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);
}

function pngOfForm(width, height, form, idat) {
  const chunks = [chunkBytes('IHDR', ihdrOf(width, height, form.colourType))];
  if (form.plte !== null) chunks.push(chunkBytes('PLTE', form.plte));
  if (form.trns !== null) chunks.push(chunkBytes('tRNS', form.trns));
  chunks.push(chunkBytes('IDAT', idat));
  chunks.push(chunkBytes('IEND', new Uint8Array(0)));
  return pngOf(chunks);
}

function encodeImage(rgba, width, height) {
  let best = null;
  for (const form of formsOf(rgba)) {
    const overhead = chunkOverhead(form);
    for (const choice of form.filters) {
      const data = filteredData(form.samples, width, height, form.bpp, choice);
      const zlib = deflateSync(data, SCREEN);
      const bytes = zlib.length + overhead;
      if (best === null || bytes < best.bytes) {
        best = { form, data, bytes };
      }
    }
  }
  // Final write of the winner: my optimal-parse deflate, falling back to
  // zlib level 9 when it is not smaller.
  let idat = deflateOptimal(best.data);
  const z9 = deflateSync(best.data, { level: 9, memLevel: 9, strategy: constants.Z_DEFAULT_STRATEGY });
  if (z9.length < idat.length) idat = new Uint8Array(z9);
  return pngOfForm(width, height, best.form, idat);
}

// ---------- Main ----------
for (const id of readdirSync(IN_DIR).sort()) {
  const image = decodePng(new Uint8Array(readFileSync(join(IN_DIR, id, 'image.png'))));
  mkdirSync(join(OUT_DIR, id), { recursive: true });
  writeFileSync(join(OUT_DIR, id, 'image.png'), encodeImage(image.rgba, image.width, image.height));
}

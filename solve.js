// A fast drop-in for makefun-diff 1.0.0 (make.fun's own patch format), written from the
// specification in the kit's RULES.txt (which restates makefun-diff's own header rule):
//
// Lines. A text is cut after every "\n" (the only separator; "\r" is part of its line);
// a last line with no "\n" is a line too; two lines are equal only when they are the same
// code units, their "\n" (or its absence) included.
//
// The edit script. The common prefix of lines is kept, then the common suffix of the
// lines left. Between them, Myers's greedy search from the first lines: for d edits and
// each diagonal k = x - y, the furthest point a path of d edits reaches on k is either
// one old line past the furthest (d-1)-point on diagonal k - 1 (a deletion) or one new
// line past the furthest (d-1)-point on diagonal k + 1 (an insertion), whichever lies
// further into the old text, and the deletion when both reach the same point; a move
// past the end of either text is no candidate, and no edge diagonal is pruned. From that
// point the path follows every run of lines equal in both as far as it goes. The first
// path to reach the ends of both texts is the script.
//
// The patch. "makefun-diff/1 old=N new=M hunks=H deleted=D inserted=I", then per hunk
// "@ os ol ns nl" (os one more than the old lines before the hunk) and one line per line
// it covers: "=" kept, "-" deleted, "+" inserted; each run of changes lists its
// deletions before its insertions; up to 3 kept lines before and after each run; two
// runs at most 6 kept lines apart share a hunk. A line that ends its text with no
// newline is written with one and followed by a line "%". Identical texts are the
// first line alone.
//
// Speed. The reference keeps, per diagonal, a linked list of path components — an
// allocation per step, and the search is quadratic in the edits. Here the furthest x
// per diagonal lives in Int32Arrays, one compact snapshot per d is kept for backtracking,
// and the script is rebuilt by walking those snapshots backwards, re-applying the same
// choice rule (furthest x, deletion on a tie) at every step. No per-step allocation, no
// string copying in the search. Two more things keep the hot loop tight: lines are
// compared by a cheap 32-bit hash first (a hit is always confirmed with a real string
// compare, so a hash collision can never change the answer), and each snapshot is padded
// with zero slots at both ends, so the two neighbours of every diagonal are always
// in-bounds numbers and the candidate pick is one branchless max.

const KEEP = 0;
const DEL = 1;
const INS = 2;

/** The kept lines a hunk shows before and after each change run. */
const CONTEXT = 3;

/** A text's lines, each with its "\n" (the last one without, when the text does not end in one). */
function tokenize(text) {
  const parts = text.split('\n');
  const last = parts.length - 1;
  const lines = new Array(parts.length);
  for (let i = 0; i < last; i++) lines[i] = parts[i] + '\n';
  if (parts[last] !== '') lines[last] = parts[last];
  else lines.length = last;
  return lines;
}

/** Cheap 32-bit line hash: length + first + last-content + middle char. Equality of lines
 *  always implies equal hashes; a hash hit is confirmed with a real string compare. */
function lineHashes(L) {
  const h = new Int32Array(L.length);
  for (let i = 0; i < L.length; i++) {
    const s = L[i];
    const len = s.length;
    let x = len;
    if (len > 1) {
      x = Math.imul(x, 31) + s.charCodeAt(0);
      x = Math.imul(x, 31) + s.charCodeAt(len - 2);
      x = Math.imul(x, 31) + s.charCodeAt(len >> 1);
    } else if (len === 1) {
      x = Math.imul(x, 31) + s.charCodeAt(0);
    }
    h[i] = x;
  }
  return h;
}

/**
 * The edit-script runs of a[pa0..pa1) into b[pb0..pb1): [{ kind, count }], in order.
 * Myers's greedy search with the rule above; the path is recovered from one snapshot
 * of the furthest x per diagonal per d. A snapshot is an Int32Array(2d+5) whose slot
 * j = k+d+2 holds the furthest x after d edits on diagonal k, plus one (0 when no path
 * reaches k); slots 0, 1 and 2d+3, 2d+4 are zero padding, so both neighbours of every k
 * are always in-bounds numbers.
 */
function myersRuns(a, pa0, pa1, b, pb0, pb1) {
  const A = a.slice(pa0, pa1);
  const B = b.slice(pb0, pb1);
  const N = A.length;
  const M = B.length;
  if (N === 0 && M === 0) return [];
  const hA = lineHashes(A);
  const hB = lineHashes(B);
  // snaps[d] is the snapshot after d edits, indexed by (k + d + 2).
  const snaps = [];

  // d = 0: the snake from (0, 0).
  let prev = new Int32Array(5);
  let x = 0;
  let y = 0;
  while (x < N && y < M && hA[x] === hB[y] && A[x] === B[y]) {
    x++;
    y++;
  }
  prev[2] = x + 1;
  snaps.push(prev);
  if (x === N && y === M) return x > 0 ? [{ kind: KEEP, count: x }] : [];

  let D = -1;
  let kFinal = 0;
  for (let d = 1; d <= N + M; d++) {
    const cur = new Int32Array(2 * d + 5);
    let found = false;
    for (let j = 2, k = -d; k <= d; k += 2, j += 2) {
      const xDel = prev[j - 2];
      const xIns = prev[j];
      // A deletion is a candidate only while an old line is left; an insertion only
      // while a new line is left. Furthest x wins; the deletion wins a tie (-1 is
      // below every real x, so one max covers both cases and the no-candidate case).
      const cd = xDel > 0 && xDel - 1 < N ? xDel : -1;
      const ci = xIns > 0 && (xIns - 1) - (k + 1) < M ? xIns - 1 : -1;
      const x0 = cd >= ci ? cd : ci;
      if (x0 < 0) continue;
      let xx = x0;
      let yy = x0 - k;
      let rem = N - xx;
      const remB = M - yy;
      if (remB < rem) rem = remB;
      while (rem > 0 && hA[xx] === hB[yy]) {
        if (A[xx] !== B[yy]) break;
        xx++;
        yy++;
        rem--;
      }
      cur[j] = xx + 1;
      if (xx === N && yy === M) {
        D = d;
        kFinal = k;
        found = true;
        break;
      }
    }
    snaps.push(cur);
    if (found) break;
    prev = cur;
  }
  if (D < 0) throw new Error('makefun-diff: the search ended without reaching both ends');

  // Walk the snapshots backwards: at each d, re-apply the forward choice from the
  // (d-1) snapshot to find the pre-snake point, count the snake as kept lines, then
  // step to the predecessor diagonal's furthest point.
  const ops = [];
  x = N;
  y = M;
  let k = kFinal;
  for (let d = D; d >= 1; d--) {
    const sPrev = snaps[d - 1];
    const vDel = sPrev[k + d];
    const vIns = sPrev[k + d + 2];
    const candDel = vDel > 0 && vDel - 1 < N ? vDel : -1;
    const candIns = vIns > 0 && (vIns - 1) - (k + 1) < M ? vIns - 1 : -1;
    let x0;
    let del;
    if (candDel >= 0 && candDel >= candIns) {
      x0 = candDel;
      del = true;
    } else {
      x0 = candIns;
      del = false;
    }
    const snake = x - x0;
    if (snake > 0) ops.push({ kind: KEEP, count: snake });
    ops.push({ kind: del ? DEL : INS, count: 1 });
    const pk = del ? k - 1 : k + 1;
    x = sPrev[pk + d + 1] - 1;
    y = x - pk;
    k = pk;
  }
  if (x > 0) ops.push({ kind: KEEP, count: x });
  ops.reverse();
  const runs = [];
  for (const op of ops) {
    const last = runs[runs.length - 1];
    if (last !== undefined && last.kind === op.kind) last.count += op.count;
    else runs.push({ kind: op.kind, count: op.count });
  }
  return runs;
}

/** A line as the patch writes it: its op, the line, a newline, and "%" on a line of its own when it had none. */
function written(op, line) {
  return line.endsWith('\n') ? op + line : op + line + '\n%\n';
}

/** make.fun's own patch of input.old into input.new (the header's rule). */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const a = tokenize(input.old);
  const b = tokenize(input.new);
  const n = a.length;
  const m = b.length;
  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && a[prefix] === b[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && a[n - 1 - suffix] === b[m - 1 - suffix]) suffix++;
  const runs = [];
  if (prefix > 0) runs.push({ kind: KEEP, count: prefix });
  runs.push(...myersRuns(a, prefix, n - suffix, b, prefix, m - suffix));
  if (suffix > 0) runs.push({ kind: KEEP, count: suffix });

  // The change runs: each a stretch of deletions and insertions between two kept lines, at old line o and new line p.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r.kind === KEEP) {
      o += r.count;
      p += r.count;
      continue;
    }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r.kind === DEL) {
      c.dels += r.count;
      o += r.count;
      deleted += r.count;
    } else {
      c.ins += r.count;
      p += r.count;
      inserted += r.count;
    }
  }

  // The hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }
  const out = [`makefun-diff/1 old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) out.push(written('=', a[at]));
      for (let i = 0; i < c.dels; i++) out.push(written('-', a[c.o + i]));
      for (let i = 0; i < c.ins; i++) out.push(written('+', b[c.p + i]));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written('=', a[at]));
  }
  return out.join('');
}

// solve.js — a faster drop-in for makefun-diff 1.0.0.
//
// run(input) returns exactly what makefun-diff 1.0.0 returns for { old, new }:
// the same patch string, bit for bit. The algorithm follows the rule the house
// states in its header: common prefix, then common suffix, then Myers's greedy
// search between them (deletion wins a tie, no edge-diagonal pruning, every
// equal run followed as far as it goes), then the same hunk layout.
//
// The speed comes from the representation, not from a different search:
//  - lines are interned to integer ids once, so the hot loop compares ints;
//  - the search keeps one flat Int32Array per depth (the furthest old-line
//    count reached on each diagonal, -1 for no path) instead of allocating a
//    linked path object per step;
//  - the edit script is rebuilt afterwards by backtracking the stored trace,
//    applying the same move choice the forward search made at each depth.

/** The patch's first word. */
export const FORMAT = 'makefun-diff/1';

/** The kept lines a hunk shows before and after each change run. */
export const CONTEXT = 3;

const KEEP = '=';
const DELETE = '-';
const INSERT = '+';

/** One id per distinct line string (code units, the trailing "\n" included). */
const intern = new Map();
let nextId = 0;
function idOf(line) {
  let id = intern.get(line);
  if (id === undefined) {
    id = nextId++;
    intern.set(line, id);
  }
  return id;
}

/** A text's lines, each with its "\n" (the last one without, when the text does not end in one). */
export function tokenize(text) {
  const parts = text.split('\n');
  const lines = [];
  const last = parts.length - 1;
  for (let i = 0; i < last; i++) lines.push(parts[i] + '\n');
  if (parts[last] !== '') lines.push(parts[last]);
  return lines;
}

/**
 * The runs of the edit script of A into B (Int32Array line ids, lengths n, m):
 * [{ kind, count }], in order. The forward pass stores every depth's V array;
 * the backtrack replays the same move choice at each depth.
 */
function myersRuns(A, B, n, m) {
  // traces[d] is Int32Array(d + 1): for diagonal k (index (k + d) / 2), the
  // old-line count reached after that depth's snake, or -1 for no path.
  const traces = [];

  // Depth 0: the snake from (0, 0).
  const v0 = new Int32Array(1);
  let x = 0;
  let y = 0;
  while (x < n && y < m && A[x] === B[y]) {
    x++;
    y++;
  }
  v0[0] = x;
  traces.push(v0);
  if (x === n && y === m) return x === 0 ? [] : [{ kind: KEEP, count: x }];

  let D = -1;
  let kEnd = 0;
  const maxD = n + m;
  for (let d = 1; d <= maxD; d++) {
    const Vcur = new Int32Array(d + 1);
    const Vprev = traces[d - 1];
    let done = false;
    for (let j = 0; j <= d; j++) {
      const k = 2 * j - d;
      const rem = j > 0 ? Vprev[j - 1] : -1;
      const add = j < d ? Vprev[j] : -1;
      let xx;
      // Deletion when it reaches at least as far into the old text as the
      // insertion (the tie goes to the deletion); insertion otherwise.
      if (rem !== -1 && rem < n && (add === -1 || add - k > m || rem + 1 >= add)) {
        xx = rem + 1;
      } else if (add !== -1 && add - k <= m) {
        xx = add;
      } else {
        Vcur[j] = -1;
        continue;
      }
      let yy = xx - k;
      while (xx < n && yy < m && A[xx] === B[yy]) {
        xx++;
        yy++;
      }
      Vcur[j] = xx;
      if (xx === n && yy === m) {
        D = d;
        kEnd = k;
        done = true;
        break;
      }
    }
    traces.push(Vcur);
    if (done) break;
  }
  if (D === -1) throw new Error('diff-speed: the search ended without reaching both ends');

  // Backtrack: replay each depth's move, from the end back to depth 0.
  const rev = [];
  let cx = n;
  let ck = kEnd;
  for (let d = D; d >= 1; d--) {
    const Vprev = traces[d - 1];
    const j = (ck + d) >> 1;
    const rem = j > 0 ? Vprev[j - 1] : -1;
    const add = j < d ? Vprev[j] : -1;
    const canRemove = rem !== -1 && rem < n;
    const canAdd = add !== -1 && add - ck <= m;
    let snakeLen;
    let prevX;
    let prevK;
    let kind;
    if (canRemove && (!canAdd || rem + 1 >= add)) {
      snakeLen = cx - (rem + 1);
      prevX = rem;
      prevK = ck - 1;
      kind = DELETE;
    } else {
      snakeLen = cx - add;
      prevX = add;
      prevK = ck + 1;
      kind = INSERT;
    }
    if (snakeLen > 0) rev.push({ kind: KEEP, count: snakeLen });
    rev.push({ kind, count: 1 });
    cx = prevX;
    ck = prevK;
  }
  if (cx > 0) rev.push({ kind: KEEP, count: cx });

  // Reverse into forward order, merging runs of one kind.
  const runs = [];
  for (let i = rev.length - 1; i >= 0; i--) {
    const r = rev[i];
    const last = runs[runs.length - 1];
    if (last !== undefined && last.kind === r.kind) last.count += r.count;
    else runs.push({ kind: r.kind, count: r.count });
  }
  return runs;
}

/** A line as the patch writes it: its op, the line, a newline, and "%" on a line of its own when it had none. */
function written(op, line) {
  return line.endsWith('\n') ? op + line : op + line + '\n%\n';
}

/** make.fun's own patch of input.old into input.new, computed fast. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('diff-speed: the input is { old, new }, two strings');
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

  const nMid = n - prefix - suffix;
  const mMid = m - prefix - suffix;
  const A = new Int32Array(nMid);
  const B = new Int32Array(mMid);
  for (let i = 0; i < nMid; i++) A[i] = idOf(a[prefix + i]);
  for (let i = 0; i < mMid; i++) B[i] = idOf(b[prefix + i]);

  const runs = [];
  if (prefix > 0) runs.push({ kind: KEEP, count: prefix });
  runs.push(...myersRuns(A, B, nMid, mMid));
  if (suffix > 0) runs.push({ kind: KEEP, count: suffix });

  // The change runs: each a stretch of deletions and insertions between two kept lines.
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
    if (r.kind === DELETE) {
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

  const out = [`${FORMAT} old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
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
      for (; at < c.o; at++) out.push(written(KEEP, a[at]));
      for (let i = 0; i < c.dels; i++) out.push(written(DELETE, a[c.o + i]));
      for (let i = 0; i < c.ins; i++) out.push(written(INSERT, b[c.p + i]));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written(KEEP, a[at]));
  }
  return out.join('');
}

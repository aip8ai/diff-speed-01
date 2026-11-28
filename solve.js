// diff-speed-01: a fast drop-in replacement for makefun-diff 1.0.0.
//
// run(input) returns make.fun's own patch of input { old, new } as one string,
// byte-identical to makefun-diff 1.0.0. The rule it implements:
//
// Lines: a text is cut after every "\n" (the only separator; "\r" is part of its
// line), and a last line with no "\n" is a line too. Two lines are equal only
// when they are the same code units, their "\n" (or its absence) included.
//
// Edit script: the common prefix of lines is kept, then the common suffix of
// the lines left; between them Myers's greedy search runs from the first lines.
// For d = 0, 1, 2, ... edits and each diagonal k = x - y from -d to d in steps
// of 2, the furthest point a path of d edits reaches on k is either one old
// line past the furthest (d-1)-point on diagonal k - 1 (a deletion) or one new
// line past the furthest (d-1)-point on diagonal k + 1 (an insertion), whichever
// lies further into the old text, and the deletion when both reach one point; a
// move past the end of either text is no candidate, and no edge diagonal is
// pruned. From that point the path follows every run of lines equal in both as
// far as it goes. The first path to reach the ends of both texts is the script.
//
// Patch: a first line "makefun-diff/1 old=N new=M hunks=H deleted=D inserted=I",
// then each hunk: a line "@ os ol ns nl" (os one more than the old lines before
// the hunk, ol the old lines it covers, ns and nl the same in the new text) and
// one line per line it covers: "=" and the line for a kept line, "-" for a
// deleted one, "+" for an inserted one. Each run of changes lists its deletions
// before its insertions and shows up to 3 kept lines before and after it, and
// two runs at most 6 kept lines apart share a hunk. A line that ends its text
// with no newline is written with one and followed by a line "%". Identical
// texts are the first line alone.
//
// Speed: lines are interned to integer ids once (all later comparisons are
// integer compares), and the Myers search keeps one Int32Array snapshot of its
// furthest points per edit distance, so the edit script is recovered by
// backtracking instead of by carrying a linked list of components per diagonal.

const KEEP = 0;
const DELETE = 1;
const INSERT = 2;

/** Kept lines shown before and after each change run. */
const CONTEXT = 3;

/** A diagonal with no path on it, in a snapshot row: the largest Int32, so both
 *  candidate checks fail for it on their own (xRem + 1 < n and xAdd - k < m). */
const DEAD = 2147483647;

/**
 * Intern a text's lines to integer ids. parts is the text split on '\n': line
 * i is parts[i] with a '\n' for i < last, and parts[last] without one when it
 * is not empty. A line's id is its string's id times two plus one when it has
 * a '\n', so two lines share an id exactly when they are the same code units,
 * their '\n' (or its absence) included. ids has one entry per line.
 */
function internParts(parts, map, ids) {
  const last = parts.length - 1;
  for (let i = 0; i < last; i++) {
    const s = parts[i];
    let id = map.get(s);
    if (id === undefined) {
      id = map.size;
      map.set(s, id);
    }
    ids[i] = id * 2 + 1;
  }
  if (parts[last] !== '') {
    const s = parts[last];
    let id = map.get(s);
    if (id === undefined) {
      id = map.size;
      map.set(s, id);
    }
    ids[last] = id * 2;
  }
}

/**
 * The runs of the edit script of oldIds into newIds: [{ kind, count }] in
 * order, kinds KEEP / DELETE / INSERT. Runs the forward greedy Myers search,
 * snapshots one Int32Array of furthest old positions per edit distance, then
 * backtracks from the first point to reach both ends, re-applying the forward
 * choice rule at every step so the script is the search's own.
 */
function editRuns(oldIds, newIds) {
  const n = oldIds.length;
  const m = newIds.length;
  if (n === 0 && m === 0) return [];

  // One flat Int32Array holds every snapshot row: row d starts at d * (d + 1) / 2
  // and has d + 1 entries, entry j the furthest old position (last old line
  // consumed, -1 for none) reached on diagonal k = 2j - d, DEAD when no path
  // of d edits reaches that diagonal. The array doubles as the search grows.
  let cap = 1 << 20;
  let V = new Int32Array(cap);
  const ensure = (need) => {
    if (need <= cap) return;
    let nc = cap;
    while (nc < need) nc *= 2;
    const nv = new Int32Array(nc);
    nv.set(V);
    V = nv;
    cap = nc;
  };

  // d = 0: one snake from (-1, -1) on diagonal 0.
  let x = -1;
  while (x + 1 < n && x + 1 < m && oldIds[x + 1] === newIds[x + 1]) x++;
  V[0] = x;
  if (x + 1 >= n && x + 1 >= m) {
    return x + 1 > 0 ? [{ kind: KEEP, count: x + 1 }] : [];
  }

  let foundD = -1;
  let foundK = 0;
  let foundX = 0;
  for (let d = 1; d <= n + m; d++) {
    const prevOff = ((d - 1) * d) >> 1;
    const curOff = (d * (d + 1)) >> 1;
    ensure(curOff + d + 1);
    const W = V;
    // Diagonal k = -d, the first one: only the insertion's path exists (from
    // diagonal k + 1 = -d + 1, the previous row's entry 0).
    let xAdd = W[prevOff];
    if (xAdd + d < m) {
      x = xAdd;
      let y = x + d;
      let xn = x + 1;
      let yn = y + 1;
      while (xn < n && yn < m && oldIds[xn] === newIds[yn]) {
        xn++;
        yn++;
      }
      x = xn - 1;
      y = yn - 1;
      W[curOff] = x;
      if (x + 1 >= n && y + 1 >= m) {
        foundD = d;
        foundK = -d;
        foundX = x;
        break;
      }
    } else {
      W[curOff] = DEAD;
    }
    // Interior diagonals k = -d + 2 .. d - 2, both paths exist: with
    // j = (k + d) / 2 - 1 running 0 .. d - 2, the deletion's path is the
    // previous row's entry j and the insertion's is entry j + 1.
    let k = -d + 2;
    let ci = curOff + 1;
    let pi = prevOff;
    for (let j = 0; j <= d - 2; j++) {
      const xRem = W[pi];
      xAdd = W[pi + 1];
      pi++;
      const canRemove = xRem + 1 < n;
      const canAdd = xAdd - k < m;
      if (!canRemove && !canAdd) {
        W[ci++] = DEAD;
        k += 2;
        continue;
      }
      // The candidate further into the old text, the deletion on a tie.
      const byDeletion = canRemove ? xRem + 1 : -2;
      const byInsertion = canAdd ? xAdd : -2;
      x = byDeletion >= byInsertion ? xRem + 1 : xAdd;
      // Follow the diagonal over every line equal in both.
      let y = x - k;
      let xn = x + 1;
      let yn = y + 1;
      while (xn < n && yn < m && oldIds[xn] === newIds[yn]) {
        xn++;
        yn++;
      }
      x = xn - 1;
      y = yn - 1;
      W[ci++] = x;
      if (x + 1 >= n && y + 1 >= m) {
        foundD = d;
        foundK = k;
        foundX = x;
        break;
      }
      k += 2;
    }
    if (foundD >= 0) break;
    // Diagonal k = d, the last one: only the deletion's path exists (from
    // diagonal k - 1 = d - 1, the previous row's entry d - 1).
    const xRem = W[prevOff + d - 1];
    if (xRem + 1 < n) {
      x = xRem + 1;
      let y = x - d;
      let xn = x + 1;
      let yn = y + 1;
      while (xn < n && yn < m && oldIds[xn] === newIds[yn]) {
        xn++;
        yn++;
      }
      x = xn - 1;
      y = yn - 1;
      W[curOff + d] = x;
      if (x + 1 >= n && y + 1 >= m) {
        foundD = d;
        foundK = d;
        foundX = x;
        break;
      }
    } else {
      W[curOff + d] = DEAD;
    }
  }
  if (foundD < 0) throw new Error('diff-speed-01: the search ended without reaching both ends');

  // Backtrack: at (d, k) re-apply the forward choice rule to find the point
  // the snake started from, record that snake and the one edit before it,
  // then step back onto the diagonal the edit came from.
  const segs = [];
  let d = foundD;
  let k = foundK;
  x = foundX;
  while (d >= 1) {
    const prevOff = ((d - 1) * d) >> 1;
    // k and d share parity, so (k + d) / 2 is one index: the insertion's
    // entry, with the deletion's entry one slot before it.
    const j = (k + d) >> 1;
    let xRem = DEAD;
    let xAdd = DEAD;
    if (k > -d) xRem = V[prevOff + j - 1];
    if (k < d) xAdd = V[prevOff + j];
    const canRemove = xRem + 1 < n;
    const canAdd = xAdd - k < m;
    const byDeletion = canRemove ? xRem + 1 : -2;
    const byInsertion = canAdd ? xAdd : -2;
    let xPre;
    let del;
    if (byDeletion >= byInsertion) {
      xPre = xRem + 1;
      del = true;
    } else {
      xPre = xAdd;
      del = false;
    }
    const snake = x - xPre;
    if (snake > 0) segs.push([KEEP, snake]);
    segs.push([del ? DELETE : INSERT, 1]);
    if (del) {
      k = k - 1;
      x = xRem;
    } else {
      k = k + 1;
      x = xAdd;
    }
    d--;
  }
  if (x + 1 > 0) segs.push([KEEP, x + 1]);

  // The segments were collected backwards; reverse them and merge neighbours
  // of one kind (a deletion or insertion run grows by one line per edit).
  const runs = [];
  for (let i = segs.length - 1; i >= 0; i--) {
    const s = segs[i];
    const last = runs[runs.length - 1];
    if (last !== undefined && last.kind === s[0]) last.count += s[1];
    else runs.push({ kind: s[0], count: s[1] });
  }
  return runs;
}

/**
 * A line as the patch writes it: its op, the line's text, a newline, and "%" on
 * a line of its own when the line had none. part is the line's text without
 * its "\n"; nl says whether it had one.
 */
function written(op, part, nl) {
  return nl ? op + part + '\n' : op + part + '\n%\n';
}

/** make.fun's own patch of input.old into input.new. */
export function run(input) {
  const pa = input.old.split('\n');
  const pb = input.new.split('\n');
  const lastA = pa.length - 1;
  const lastB = pb.length - 1;
  const n = lastA + (pa[lastA] !== '' ? 1 : 0);
  const m = lastB + (pb[lastB] !== '' ? 1 : 0);

  const map = new Map();
  const ai = new Int32Array(n);
  const bi = new Int32Array(m);
  internParts(pa, map, ai);
  internParts(pb, map, bi);

  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && ai[prefix] === bi[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && ai[n - 1 - suffix] === bi[m - 1 - suffix]) suffix++;

  const runs = [];
  if (prefix > 0) runs.push({ kind: KEEP, count: prefix });
  const mid = editRuns(ai.subarray(prefix, n - suffix), bi.subarray(prefix, m - suffix));
  for (let i = 0; i < mid.length; i++) runs.push(mid[i]);
  if (suffix > 0) runs.push({ kind: KEEP, count: suffix });

  // The change runs: each a stretch of deletions and insertions between two kept lines, at old line o and new line p.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (let i = 0; i < runs.length; i++) {
    const r = runs[i];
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
  for (let i = 0; i < changes.length; i++) {
    const c = changes[i];
    const h = hunks[hunks.length - 1];
    const prev = h === undefined ? undefined : h[h.length - 1];
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }

  const out = [`makefun-diff/1 old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (let hi = 0; hi < hunks.length; hi++) {
    const h = hunks[hi];
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    // One string per hunk instead of one array entry per line: fewer pushes
    // and a shorter join for hunks with many lines.
    let body = '';
    let at = oldStart;
    for (let ci = 0; ci < h.length; ci++) {
      const c = h[ci];
      for (; at < c.o; at++) body += written('=', pa[at], at < lastA);
      for (let j = 0; j < c.dels; j++) body += written('-', pa[c.o + j], c.o + j < lastA);
      for (let j = 0; j < c.ins; j++) body += written('+', pb[c.p + j], c.p + j < lastB);
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) body += written('=', pa[at], at < lastA);
    out.push(body);
  }
  return out.join('');
}

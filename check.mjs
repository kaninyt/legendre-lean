// Independent finite checks for Windows.lean. Run with: node check.mjs
import assert from 'node:assert/strict';
import { performance } from 'node:perf_hooks';

const start = performance.now();
const counts = {
  boards: 0, lowerBounds: 0, balancedBoards: 0, balancedEqualities: 0,
  phaseTests: 0, admissiblePhases: 0, gainChecks: 0, strictImprovements: 0, sharpChecks: 0, familyChecks: 0, splitChecks: 0, squareIntervals: 0, squareGains: 0,
};

// Brute force only: inspect individual cells in each possible window.
// Widths larger than the board return zero, including 2q+2 for m=0.
function empty(board, h) {
  assert.ok(h > 0);
  let total = 0;
  starts: for (let left = 0; left + h <= board.length; ++left) {
    for (let i = left; i < left + h; ++i) {
      if (board[i]) continue starts;
    }
    ++total;
  }
  return total;
}

function bound(n, m, h) {
  return Math.max(0, n - (m + 1) * Math.floor(h / 2))
       + Math.max(0, n + 1 - (m + 1) * Math.ceil(h / 2));
}

// The first run is 2q cells. Each mark then starts a segment of 2b
// cells with b=q+1 for the first r segments, b=q for the rest.
function balanced(n, m) {
  const q = Math.floor(n / (m + 1)), r = n % (m + 1);
  const board = Array(2 * n).fill(false);
  let cursor = 2 * q;
  for (let i = 0; i < m; ++i) {
    assert.ok(cursor < board.length && cursor % 2 === 0);
    board[cursor] = true;
    cursor += 2 * (q + Number(i < r));
  }
  assert.equal(cursor, board.length);
  assert.equal(board.filter(Boolean).length, m);
  return board;
}

// x0 is the residue of the first mark. With no marks, all phases work.
function avoidsThree(marks, x0) {
  return marks.every(pos => (x0 + pos - marks[0]) % 3 !== 0);
}

for (let n = 1; n <= 13; ++n) {
  for (let mask = 0; mask < 2 ** n; ++mask) {
    const board = Array(2 * n).fill(false), marks = [];
    for (let i = 0; i < n; ++i) {
      if (mask & (1 << i)) {
        board[2 * i] = true;
        marks.push(2 * i + 1); // positions are one-based
      }
    }
    ++counts.boards;
    const m = marks.length, q = Math.floor(n / (m + 1)), r = n % (m + 1);
    for (let h = 1; h <= 2 * n; ++h) {
      assert.ok(empty(board, h) >= bound(n, m, h), `lower n=${n} mask=${mask} h=${h}`);
      ++counts.lowerBounds;
    }
    for (let x0 = 0; x0 <= 2; ++x0) {
      ++counts.phaseTests;
      if (!avoidsThree(marks, x0)) continue;
      ++counts.admissiblePhases;
      for (let t=1; t<=n+3; t+=3) {
        assert.ok(2*n+2*m <= 2*(m+1)*t + 3*empty(board,2*t)+2);
        assert.ok(4*n <= 4*(m+1)*t + 2*m + 3*empty(board,2*t+2)+5);
        ++counts.splitChecks;
      }
      if (q % 3 !== 1) continue;
      const W = empty(board, 2 * q) + empty(board, 2 * q + 2);
      const rhs = 4 * r + Math.abs(2 * r - m);
      assert.ok(2 * W >= rhs, `gain n=${n} mask=${mask} x0=${x0}`);
      ++counts.gainChecks;
      assert.ok(3 * W + 2 >= 6 * r + 2 * Math.abs(2 * r - m), `sharp n=${n} mask=${mask} x0=${x0}`);
      ++counts.sharpChecks;
      if (rhs > 2 * (2 * r + 1)) ++counts.strictImprovements;
    }
  }
  for (let m = 0; m <= n; ++m) {
    const board = balanced(n, m);
    ++counts.balancedBoards;
    for (let h = 1; h <= 2 * n; ++h) {
      assert.equal(empty(board, h), bound(n, m, h), `balanced n=${n} m=${m} h=${h}`);
      ++counts.balancedEqualities;
    }
  }
}

// n=4, m=3, q=1, r=0. The balanced marks 3,5,7 occupy all three
// residues, so no shift can avoid 0. Marks 1,5,7 attain the rounded gain.
const example = [1, 3, 7]; // 17, 19, 23 in the interval (16, 25)
const cells = Array.from({ length: 8 }, (_, i) => example.includes(i + 1));
assert.ok([0, 1, 2].every(x => !avoidsThree([3, 5, 7], x)));
assert.ok(avoidsThree(example, 17 % 3));
assert.equal(empty(balanced(4, 3), 2) + empty(balanced(4, 3), 4), 1);
assert.equal(empty(cells, 2) + empty(cells, 4), 2);
// Reconstruct the equality examples from their gap data and count them directly.
function checkFamily(n, m, a, bs, x, expected) {
  const board = Array(2 * n).fill(false), marks = [];
  let cursor = 2 * a;
  for (const b of bs) {
    assert.ok(cursor < board.length && b > 0);
    marks.push(cursor + 1);
    board[cursor] = true;
    cursor += 2 * b;
  }
  assert.equal(cursor, board.length);
  assert.equal(marks.length, m);
  assert.ok(avoidsThree(marks, x));
  const q = Math.floor(n / (m + 1)), r = n % (m + 1);
  assert.equal(q % 3, 1);
  const W = empty(board, 2 * q) + empty(board, 2 * q + 2);
  assert.equal(W, expected);
  assert.equal(3 * W + 2, 6 * r + 2 * Math.abs(2 * r - m));
  ++counts.familyChecks;
}
for (let t = 0; t <= 100; t++) {
  const up = Array(t).fill([3, 2, 1]).flat().concat([2, 1, 2, 2]);
  const down = Array(t).fill([3, 4, 5]).flat().concat([4, 5, 4, 4]);
  checkFamily(6*t+9, 3*t+4, 2, up, 1, 8*t+10);
  checkFamily(12*t+20, 3*t+4, 3, down, 2, 2*t+2);
}
// Test the actual interval, in its original order, against a small sieve.
const limit = 301 ** 2;
const prime = new Uint8Array(limit).fill(1, 2);
for (let p = 2; p * p < limit; p++) {
  if (prime[p]) for (let i = p * p; i < limit; i += p) prime[i] = 0;
}
for (let n = 2; n <= 300; ++n) {
  const board = prime.slice(n*n+1, (n+1)**2);
  assert.equal(board.length, 2*n);
  const m = board.reduce((a, b) => a+b, 0);
  const q = Math.floor(n / (m+1)), r = n % (m+1);
  for (let h = 1; h <= 2*q+2; ++h) assert.ok(empty(board, h) >= bound(n, m, h));
  if (q % 3 === 1) {
    const W = empty(board, 2*q) + empty(board, 2*q+2);
    assert.ok(3*W+2 >= 6*r+2*Math.abs(2*r-m));
    ++counts.squareGains;
  }
  ++counts.squareIntervals;
}
assert.equal(counts.boards, 2 ** 14 - 2);
console.log('n=4 m=3: W=1 for balanced marks, W=2 for marks 1,3,7 avoiding 0 mod 3.');
console.log(JSON.stringify({ ...counts, milliseconds: Math.round(performance.now() - start) }));

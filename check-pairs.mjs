// Run with node check-pairs.mjs. Large-range checks verify arithmetic only.
// No data for prime gaps near 10^20 are assumed or reproduced by this script.
import assert from 'node:assert/strict';

function capacity(x,d,r) {
  let total = 0n;
  for (let j = 1n; j <= r; ++j) {
    const width = x/j;
    if (width > d) total += width-d;
  }
  return total;
}

const required = 300000000n, gap = 1724n;
const base = 68000000000000000000n, extended = 100000000000000000000n;
let lo = 70500000000000n;
const capacities = [];
for (const [hi,x,d,r,expected] of [
  [80000000000000n, 47439990n, 54593n, 868n, 301011340n],
  [100000000000000n, 53832612n, 85301n, 631n, 324365741n],
  [200000000000000n, 67290766n, 341204n, 197n, 327305472n],
  [500000000000000n, 134581532n, 2132524n, 63n, 501988225n],
]) {
  assert.ok(lo <= hi && hi <= base);
  assert.ok(hi*hi + 2n*hi <= d*gap*base);
  assert.ok(x*gap*gap <= 2n*lo);
  const value = capacity(x,d,r);
  assert.equal(value,expected);
  assert.ok(value >= required);
  capacities.push(value.toString());
  lo = hi;
}

// GapCover.transfer uses a concave quadratic budget. Verify both ends.
for (const [B,hi] of [[base,78000000000000000n],[extended,115000000000000000n]]) {
  assert.ok(lo <= hi && hi <= B);
  for (const n of [lo,hi]) {
    assert.ok(gap*n*n + required*gap*gap*B <= 2n*n*B);
  }
}

// Verify the gap hypothesis independently for a smaller B, checking every
// gap and also the first prime at or above B. Store only odd candidates.
const B = 2**26, G = 220, limit = B+G;
const composite = new Uint8Array((limit>>>1)+1);
composite[0] = 1;
for (let p=3; p*p<=limit; p+=2) {
  if (composite[p>>>1]) continue;
  for (let j=p*p; j<=limit; j+=2*p) composite[j>>>1]=1;
}
let previous = 2, maxStep = 2;
for (let p=3; p<=limit && previous<B; p+=2) {
  if (composite[p>>>1]) continue;
  maxStep = Math.max(maxStep,p-previous);
  previous = p;
}
assert.ok(previous>=B && maxStep<=G);

function primeAfter(start) {
  assert.ok(start >= 0n && start < BigInt(B));
  for (let t=Number(start)+1; t<=Number(start)+G; ++t) {
    if (t===2 || ((t&1) && !composite[t>>>1])) return BigInt(t);
  }
  assert.fail('A covered block has no prime');
}

const examples = [];
for (const n of [100000n,120000n,150000n,170000n,200000n]) {
  const g = BigInt(G), block = g*BigInt(B);
  const x = 2n*n/(g*g), d = (n*n + 2n*n + block-1n)/block;
  const ps = new Set(), products = new Set();
  for (let j=1n; j<=x; ++j) {
    for (let i=0n; (d+i+1n)*j<=x; ++i) {
      const p = primeAfter((d+i)*g);
      const q = primeAfter(n*n/p + (j-1n)*g);
      assert.ok(p<n && n<q && n*n<p*q && p*q<(n+1n)**2n);
      assert.ok(!products.has(p*q));
      products.add(p*q);
      ps.add(p);
    }
  }
  assert.equal(BigInt(products.size),capacity(x,d,x));
  assert.ok(products.size > ps.size); // at least one p was reused
  examples.push({n:Number(n),smallPrimes:ps.size,distinctProducts:products.size});
}

// Directly mark every multiple of every nontrivial square, then compare
// the true odd squarefree prefix count with the six-modulus majorant.
const lastL = 100000;
const nonfree = new Uint8Array(lastL+1);
for (let r=2; r*r<=lastL; ++r) {
  for (let v=r*r; v<=lastL; v+=r*r) nonfree[v] = 1;
}
let allowed=0n, squareFree=0n;
for (let L=0; L<=lastL; ++L) {
  if (L%2 && !nonfree[L]) ++squareFree;
  if ([2,9,25,49,121,169].every(m => L%m!==0)) ++allowed;
  assert.ok(squareFree<=allowed);
  assert.ok(450900450n*allowed <= 185794560n*BigInt(L)+6729552976n);
  if (L>=7257) assert.ok(1000n*allowed<=415n*BigInt(L));
}
console.log({capacities,budgetEndpoints:4,smallCover:B,maxStep,examples,
             oddPrefixes:lastL+1,oddSquareFree:Number(squareFree),candidates:Number(allowed)});

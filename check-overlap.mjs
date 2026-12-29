// Exhaustive small overlap tests. No prime distribution estimate is assumed.
// The rational interval comparisons use only BigInt arithmetic.
import assert from 'node:assert/strict';

function prime(x) {
  if (x<2n) return false;
  for (let i=2n; i*i<=x; ++i) if (x%i===0n) return false;
  return true;
}
const cmp = (x,y) => x<y ? -1 : x>y ? 1 : 0;
const less = (a,b) => a.hi*b.p<=b.lo*a.p;
const overlaps = (a,b) => !less(a,b) && !less(b,a);
const make = (n,p) => ({n,p,lo:n*n,hi:(n+1n)**2n});
for (const P of [5n,9n,15n]) {
  const M=40n*P*P, labels=[], all=[];
  for (let p=2n; p<=2n*P; ++p) if (prime(p)) labels.push(p);
  for (let n=M; n<=2n*M; ++n) for (const p of labels) all.push(make(n,p));
  all.sort((a,b)=>cmp(a.lo*b.p,b.lo*a.p));
  const collisions=new Set();
  let active=[], pair;
  for (const b of all) {
    active=active.filter(a=>!less(a,b));
    for (const a of active) {
      assert.ok(overlaps(a,b));
      assert.notEqual(a.n,b.n);
      assert.notEqual(a.p,b.p);
      const key = a.n<b.n ? [a.n,b.n] : [b.n,a.n];
      assert.ok(!collisions.has(String(key)));
      collisions.add(String(key));
      pair ??= key;
    }
    active.push(b);
  }
  assert.ok(pair);
  const ns=[...pair];
  for (let n=M; ns.length<4; ++n) if (!ns.includes(n)) ns.push(n);
  const keep=[], R=labels.length-ns.length+1;
  for (const n of ns) {
    const safe=labels.filter(p=>ns.every(m=>m===n ||
      labels.every(q=>!overlaps(make(n,p),make(m,q)))));
    assert.ok(safe.length>=R);
    keep.push(...safe.slice(0,R).map(p=>make(n,p)));
  }
  assert.equal(keep.length,ns.length*R);
  for (const [i,a] of keep.entries()) for (const b of keep.slice(i+1)) assert.ok(!overlaps(a,b));
  console.log({P,M,windows:all.length,offDiagonalPairs:collisions.size,kept:keep.length});
}

// Check packing at large scales without testing the number of primes in a window.
function rootCeil(x,d) {
  let l=0n, r=1n;
  while (r**d<x) r*=2n;
  while (r-l>1n) {
    const m=(l+r)/2n;
    if (m**d<x) l=m; else r=m;
  }
  return r;
}
let boxes=0;
for (const [M,P] of [[10n**30n,10000n],[10n**42n,1000000n],[10n**66n,10000000000n]]) {
  const X=M*M/P,H=M/P;
  assert.ok(40n*P*P<=M && (16n*P)**11n<=M*M);
  const step=rootCeil(3n**20n*X**9n,20n);
  const count=rootCeil(H**20n/(4n**20n*X**9n)+1n,20n)-1n;
  assert.ok(count>=1n && (4n*count)**20n * X**9n<=H**20n);
  assert.ok(count*step*(2n*P) <= 2n*M && (4n*X+count*step)**9n <= (step-1n)**20n);
  for (const n of [M,2n*M]) for (const p of [P,2n*P-1n]) {
    const start=n*n/p+1n;
    let last=0n;
    for (let i=0n; i<count; ++i) {
      const r=start+i*step, stop=r+rootCeil(r**9n,20n);
      assert.ok(n*n < r*p && stop*p < (n+1n)**2n && last<r);
      last=stop; ++boxes;
    }
  }
}
console.log({packedTestIntervals:boxes});

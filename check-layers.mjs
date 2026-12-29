// Run with node check-layers.mjs. This checks the arithmetic of the
// conditional large bounds, not the large prime-gap tables or analytic
// prime-count estimates. The small models below test every start u < B.
import assert from 'node:assert/strict';

// Prove cap < exp(L) by the positive Taylor sum through degree 100.
// At step i, num/den = sum_{j=0}^i L^j/j! with den = i!.
function checkExponential(cap,L) {
  let num=1n, den=1n, power=1n;
  for (let i=1n; i<=100n; ++i) {
    den*=i;
    power*=L;
    num=num*i+power;
  }
  assert.ok(cap*den < num);
}

const required=20000000000n;
const cases=[
  [68000000000000000000n,1724n,78000000000000000n],
  [100000000000000000000n,1724n,115000000000000000n],
  [144500000000000000000n,1854n,155000000000000000n],
];
let endpoints=0;
for (const [B,G,top] of cases) {
  let lo=70500000000000n;
  const floors=[];
  for (const [hi,J,L,cap,expectedHarm] of [
    [150000000000000n,900n,26n,180000000000n,7377514n],
    [700000000000000n, 80n,28n,900000000000n,4963953n],
    [top,               1n,33n,170000000000000n,999700n],
  ]) {
    assert.ok(0n<lo && lo<hi);
    assert.ok(80000000n*J*G <= 2n*lo && 2n*hi <= cap*G);
    checkExponential(cap,L);
    let harm=0n;
    for (let j=1n; j<=J; ++j) harm+=999700n/j;
    assert.equal(harm,expectedHarm);
    // The numerator is concave in x. Its minimum on this segment
    // occurs at an endpoint. The denominator is positive and fixed.
    const den=1000000n*G*L*B;
    for (const x of [lo,hi]) {
      const num=2n*x*B*harm - 1000000n*G*J*(x*x+2n*x);
      assert.ok(num >= required*den);
      floors.push((num/den).toString());
      ++endpoints;
    }
    lo=hi;
  }
  console.log({B,G,top,endpointFloors:floors});
}
assert.equal(endpoints,18);

// Small independent model. Use trial division and enumerate the least
// prime strictly above every start. Number indices never exceed 10^6+114.
const B=1000000n, G=114n;
function prime(x) {
  if (x<2) return false;
  if (x%2===0) return x===2;
  for (let d=3; d*d<=x; d+=2) if (x%d===0) return false;
  return true;
}
const next=new Uint32Array(Number(B));
let nearest=0, maxGap=0;
for (let u=Number(B+G)-1; u>=0; --u) {
  if (prime(u+1)) nearest=u+1;
  if (u>=Number(B)) continue;
  assert.ok(u<nearest && nearest<=u+Number(G));
  next[u]=nearest;
  maxGap=Math.max(maxGap,nearest-u);
}
assert.equal(maxGap,Number(G));

// Count factors with multiplicity, stopping once a third is found.
function isSemiprime(x) {
  let count=0n;
  for (let d=2n; d*d<=x; ++d) {
    while (x%d===0n) {
      x/=d;
      if (++count>2n) return false;
    }
  }
  if (x>1n) ++count;
  return count===2n;
}
const examples=[];
for (const n of [211n,788n,1300n,2900n,5300n]) {
  const end=n*n+2n*n;
  const ps=[];
  // Include some zero-contribution primes.
  for (let p=2n; p<=2n*n/G+20n; ++p) {
    if (end<p*B && prime(Number(p))) ps.push(p);
  }
  const capacity=ps.reduce((s,p)=>s+2n*n/(p*G),0n);
  const products=new Set();
  for (const p of ps) {
    for (let j=0n; j<2n*n/(p*G); ++j) {
      const start=n*n/p+j*G;
      assert.ok(start<B);
      const q=BigInt(next[Number(start)]);
      assert.ok(p<n && n<q && n*n<p*q && p*q<=end);
      assert.ok(!products.has(p*q));
      products.add(p*q);
    }
  }
  assert.equal(capacity,BigInt(products.size));
  assert.ok(capacity>0n);
  let layers=0n;
  for (let j=1n; j<=900n; ++j) {
    const eligible=BigInt(ps.filter(p=>j*(p*G)<=2n*n).length);
    layers+=eligible;
    const truncated=ps.reduce((s,p)=>{
      const slots=2n*n/(p*G);
      return s+(slots<j ? slots : j);
    },0n);
    assert.equal(layers,truncated);
    assert.ok(layers<=capacity);
  }
  assert.equal(layers,capacity);
  let actual=0n;
  for (let x=n*n+1n; x<=end; ++x) {
    if (isSemiprime(x)) ++actual;
    else assert.ok(!products.has(x));
  }
  assert.ok(capacity<=actual);
  examples.push({n,capacity,actual});
}
console.log({endpoints,smallCover:B,maxGap,examples});

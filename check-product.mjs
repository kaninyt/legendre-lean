// Run with node check-product.mjs. This verifies the finite range of
// Campbell, Lemma 2.5. The infinite range z > 100000 remains external.
//
// Write P(x) = product_{3 <= p < x} p/(p-1), over primes. We bound
//   (P(z)/log z) * (log u/P(u)),  3 <= u <= z,  7080 <= z <= 100000.
// An empty prime interval gives a ratio <= 1. Otherwise let i,j be its
// first and last primes. Moving u up to i preserves the product and can
// only increase the ratio. For fixed j, the best z is 7080 if j < 7080,
// or the limit from the right at j otherwise. The endpoint j itself
// excludes that prime. Thus we need one running maximum over i <= j.
//
// Number arithmetic is confined to exact small integer sieve indices.
// Every interval endpoint below is a BigInt in units of 10^-36.
import assert from 'node:assert/strict';

const lower = 7080, upper = 100000;
const unit = 10n ** 36n;
const ceil = (n,d) => (n+d-1n)/d;
const mul = ([a,b],[c,d]) => [a*c/unit,ceil(b*d,unit)];
function div([a,b],[c,d]) {
  assert.ok(c > 0n);
  return [a*unit/d,ceil(b*unit,c)];
}

// log(n/d) = 2 sum w^k/k for k odd, w = (n-d)/(n+d) in [0,1/3].
// Round each rational term down and up. Bound the omitted tail by
// 9/8 of the first omitted term, since successive ratios are <= 1/9.
function shortLog(n,d) {
  assert.ok(0n < d && d <= n && n <= 2n*d);
  const a=n-d, b=n+d, aa=a*a, bb=b*b;
  let num=2n*unit*a, den=b, lo=0n, hi=0n;
  for (let k=1n; k<85n; k+=2n) {
    lo += num/(den*k);
    hi += ceil(num,den*k);
    num *= aa;
    den *= bb;
  }
  return [lo,hi+ceil(9n*num,8n*85n*den)];
}
const ln2=shortLog(2n,1n);
function log(x) {
  let power=1n, k=0n;
  while (2n*power <= x) { power*=2n; ++k; }
  const [lo,hi]=shortLog(x,power);
  return [lo+k*ln2[0],hi+k*ln2[1]];
}

// Refuse to identify a maximizer if two candidates cannot be ordered
// strictly by the enclosures. This also certifies the reported witness.
function maximum(best,candidate) {
  if (!best || candidate.box[0] > best.box[1]) return candidate;
  assert.ok(candidate.box[1] < best.box[0], 'overlapping candidate intervals');
  return best;
}

// The sieve includes every prime strictly below the final real endpoint.
const composite=new Uint8Array(upper);
for (let p=2; p*p<upper; ++p) {
  if (!composite[p]) {
    for (let x=p*p; x<upper; x+=p) composite[x]=1;
  }
}
const primes=[];
for (let p=3; p<upper; ++p) if (!composite[p]) primes.push(p);
assert.equal(primes.length,9591);
assert.ok(composite[lower]); // the lower boundary is not a prime

let pref=[unit,unit], bestLeft, worst, checks=0;
for (const i of primes.keys()) {
  const j=primes[i], p=BigInt(j), lp=log(p);
  bestLeft=maximum(bestLeft,{box:div(lp,pref),u:j});
  pref=[pref[0]*p/(p-1n),ceil(pref[1]*p,p-1n)];
  // Before 7080 only the last prime preceding 7080 can be the last
  // prime of the interval. Evaluate it with z exactly 7080.
  if (j<lower && primes[i+1]<lower) continue;
  const atBoundary=j<lower;
  const lz=atBoundary ? log(BigInt(lower)) : lp;
  const box=mul(div(pref,lz),bestLeft.box);
  assert.ok(100000n*box[1] < 100113n*unit);
  worst=maximum(worst,{box,u:bestLeft.u,j,atBoundary});
  ++checks;
}
assert.ok(worst.box[0] > unit);

// Recompute the winning product as one exact fraction without prefixes.
let num=1n, den=1n;
for (const j of primes) if (worst.u<=j && j<=worst.j) {
  num*=BigInt(j);
  den*=BigInt(j-1);
}
const direct=mul([unit*num/den,ceil(unit*num,den)],
  div(log(BigInt(worst.u)),log(BigInt(worst.atBoundary ? lower : worst.j))));
const lo=direct[0]>worst.box[0] ? direct[0] : worst.box[0];
const hi=direct[1]<worst.box[1] ? direct[1] : worst.box[1];
assert.ok(unit<lo && lo<=hi && 100000n*hi<100113n*unit);
const decimal=x=>String(x/unit)+'.'+String(x%unit).padStart(36,'0');
console.log({
  oddPrimes:primes.length, lastPrimeCases:checks, u:worst.u,
  z:worst.atBoundary ? String(lower) : String(worst.j)+' (right limit)',
  supExcessLower:decimal(lo-unit), supExcessUpper:decimal(hi-unit),
});
console.log('Verified epsilon = 0.00113 for real 7080 <= z <= 100000 and 3 <= u <= z.');

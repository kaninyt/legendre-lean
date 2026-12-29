// Cross-check the second-round estimates without relying on Lean output.
// Run with node check-sieve.mjs. All large numerical tests use BigInt.
import assert from 'node:assert/strict';

const small = [2,3,5,7,11,13];
let periodCount = 0, high = 0, low = 0;
for (let j=0; j<30030; ++j) {
  const residual = 30030*periodCount - 5760*j;
  high = Math.max(high, residual);
  low = Math.min(low, residual);
  if (small.every(d => j%d !== 0)) periodCount++;
}
assert.deepEqual([periodCount,high,low], [5760,100770,-106530]);
let [D,A,E] = [30030,5760,high-low];
for (const p of [17,19,23]) [D,A,E] = [p*D,(p-1)*A,2*p*E+(p-1)*A];
assert.deepEqual([D,A,E],[223092870,36495360,12594153120]);
assert.ok(10000*A <= 1636*D && E <= 57*D);

function ceilRoot(x,d) {
  let lo = 0n, hi = 1n;
  while (hi**d < x) hi *= 2n;
  while (hi-lo>1n) {
    const mid = (lo+hi)/2n;
    if (mid**d < x) lo = mid;
    else hi = mid;
  }
  assert.ok((hi-1n)**d < x && x <= hi**d);
  return hi;
}

const threshold = ceilRoot(10n**31n,2n);
let scaleChecks = 0;
for (const n of [threshold,threshold+1n,4n*10n**15n,10n**16n,10n**24n,10n**40n]) {
  for (const H of [2n*n-1n,2n*n]) {
    const X=n*n+H;
    const a=ceilRoot(X,8n), b=ceilRoot(X**100n,317n), k=b-a;
    assert.ok(a>=7498n && H<=2n*a**4n && (80n*k)**4n <= H**3n);
    const raw=1636n*(H/(a-1n)+k) + 570000n*(H/(a*a)+1n);
    assert.ok(raw**4n <= 2060n**4n*H**3n);
    scaleChecks++;
  }
}

// Check the identities and weighted bound by enumerating the integers
// in each small interval. These tests do not assume the large-N conclusion.
const prime = new Uint8Array(4096).fill(1,2);
for (let i=2; i*i<prime.length; i++) {
  if (prime[i]) for (let j=i*i; j<prime.length; j+=i) prime[j]=0;
}
let massChecks=0;
for (const a of [24,25,29,30,31,91,188]) {
  for (const k of [0,1,2,10,50,127]) {
    for (const N of [0,1,839,840,841,842,9973,59989]) {
      const H = 3333;
      let direct=0, quotient=0;
      for (let p=a; p<a+k; ++p) if (prime[p]) {
        quotient += Math.floor((N+H)/(p*p))-Math.floor(N/(p*p));
        for (let x=N+1; x<=N+H; x++) direct += Number(x%(p*p)===0);
      }
      assert.equal(quotient,direct);
      assert.ok(10000*direct <= 1636*(Math.floor(H/(a-1))+k)+570000*(Math.floor(H/(a*a))+1));
      massChecks++;
    }
  }
}

// Check endpoint arithmetic only. This does not verify the gap records.
const G=1724n, k=47000000n, l=70500000000000n;
for (const [B,u] of [[68000000000000000000n,78800000000000000n],
                     [100000000000000000000n,115930000000000000n]]) {
  for (const n of [l,u]) {
    assert.ok(G*n*n+k*G*G*B <= 2n*n*B);
  }
}
console.log({periodCount,high,low,scaleChecks,massChecks,budgetEndpoints:4});

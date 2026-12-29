// Rigorous endpoint evaluation for WEIGHTS.md. All endpoints are BigInts in
// units of 10^-32. Analytic hypotheses and monotonicity are explained there.
// No call to a floating point logarithm, exponential or root is involved.
import assert from 'node:assert/strict';

const Q = 10n ** 32n;
const ceil = (a, b) => (a + b - 1n) / b;
function q(n, d = 1n) {
  const a = BigInt(n)*Q, b = BigInt(d);
  assert.ok(a >= 0n && b > 0n);
  return [a/b, ceil(a,b)];
}
const add = (...xs) => xs.reduce(([a,b],[c,d]) => [a+c,b+d]);
function sub([a,b],[c,d]) {
  assert.ok(a >= d);
  return [a-d,b-c];
}
const mul = (...xs) => xs.reduce(([a,b],[c,d]) => [a*c/Q, ceil(b*d,Q)]);
function div([a,b],[c,d]) {
  assert.ok(c > 0n);
  return [a*Q/d, ceil(b*Q,c)];
}
const one = q(1), two = q(2);

// For 1 <= r <= 2, log(r) = 2 sum_{k>=0} w^(2k+1)/(2k+1).
// At w <= 1/3 a geometric tail bound is 9/8 times the first omitted term.
function shortLog(n,d) {
  assert.ok(d <= n && n <= 2n*d);
  const w = q(n-d,n+d), w2 = mul(w,w);
  let p = w, s = q(0);
  for (let k=1; k<91; k+=2) {
    s = add(s,div(p,q(k)));
    p = mul(p,w2);
  }
  return mul(two,add(s,[0n,mul(q(9,8),div(p,q(91)))[1]]));
}
const ln2 = shortLog(2n,1n);
function log(n,d=1) {
  let a=BigInt(n), b=BigInt(d), k=0;
  while (a>2n*b) { b*=2n; k++; }
  return add(shortLog(a,b),mul(q(k),ln2));
}
function exp(x) {
  assert.ok(x[0]>=0n && x[1]<=13n*Q);
  let s=one, p=one;
  for (let j=1; j<=120; ++j) {
    p=div(mul(p,x),q(j));
    s=add(s,p);
  }
  // Starting at term 121 the ratio to the next term is at most 13/122.
  return add(s,[0n,mul(two,div(mul(p,x),q(121)))[1]]);
}
const invExp = x => div(one,exp(x));
const minLog = mul(q(31),log(10));
const decay = (u,v) => invExp(mul(q(u,v),minLog));

// Sum-integral comparison gives H_m - log(m+1) <= gamma <= H_m - log(m).
const m=100000;
let harmonic=q(0);
for (let i=1; i<=m; ++i) harmonic=add(harmonic,q(1,i));
const gamma=[sub(harmonic,log(m+1))[0],sub(harmonic,log(m))[1]];
const eg=exp(gamma), eps=q(113,100000), delta=q(1n,10n**14n);
const rho=add(one,delta), b=q(415,1000);
const prob=div(q(32),mul(minLog,minLog)), a=log(8,3);
const err=div(q(1600),mul(minLog,minLog,minLog));
const C=add(sub(a,q(5,8)),err);
const J=add(mul(q(15,11),a),mul(q(3),err));
const c=div(mul(eps,q(115)),eg);
const f=div(sub(mul(two,log(61,25)),div(mul(q(3),eps,q(116),invExp(q(36,25))),eg)),q(86,25));
const S=sub(mul(q(16),sub(one,delta),sub(one,prob),f),mul(b,rho,minLog,decay(7,100)));
const U=add(
  mul(add(one,prob),add(mul(q(4),J),mul(q(16),c,C),
    mul(q(10),rho,decay(1,6),add(two,c)))),
  mul(b,rho,minLog,decay(1,24),C));
// H <= 2n, n^(-1/4) <= rho * X^(-1/8).
const R=mul(q(211,1000),exp(mul(q(3,4),ln2)),rho,minLog,decay(1,8));
const result=sub(sub(S,U),mul(q(2,3),R));
const show = x => String(x/Q)+'.'+String(x%Q).padStart(32,'0');
for (const [name,[lo,hi]] of Object.entries({minLog,gamma,C,J,S,U,R,result})) {
  console.log(name,show(lo),show(hi));
}
assert.ok(exp(div(minLog,q(8)))[0] > q(7498)[1]);
assert.ok(S[0] > q(7803,1000)[1]);
assert.ok(U[1] < q(6406,1000)[0]);
assert.ok(R[1] < q(7,2000)[0]);
assert.ok(result[0] > q(1394,1000)[1]);
console.log('Endpoint enclosures passed. The external sieve estimates are not tested here.');

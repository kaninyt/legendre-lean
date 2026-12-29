# 相邻平方数之间的筛法与空窗口 · Lean 4

**第五轮进展**　本轮研究恰好等于两个不同质数乘积的整数，两个方向的假设和结论各不相同。

| 研究对象 | 本轮结果 | 证明范围 |
| --- | --- | --- |
| [有限范围每个平方区间](PAIRS.md) | $70\,500\,000\,000\,000\le n\le78\,000\,000\,000\,000\,000$ 时每段至少 200 亿个不同半素数，更大的两个条件范围见正文 | Lean 证明从有限素数间距和分层质数计数界到结论的推理。后者在文中由 Büthe 的估计导出 |
| [较小因子随区间位置增长](EXCEPTIONS.md) | 对充分大的 $M$，$M\le n\le2M$ 中除 $O_\varepsilon(M^{8/55+\varepsilon})$ 个例外外，每段有 $\gg_\varepsilon M/\log M$ 个半素数，较小因子在 $[M^{1/6},M^{2/11}]$ | Lean 验证交叠、选取、短区间放置和例外数传递。渐近推导使用 Järviniemi 定理 3.2 及素数定理 |

定理和文献之间的衔接说明见各自的研究笔记。两条结果均未证明每个相邻平方开区间都含质数，也不声称文献最优。

The fifth round studies products of two distinct primes. The finite-range count takes a prime-gap cover and prime-count estimates as inputs. The separate exceptional-set argument concerns growing smaller factors. Lean checks the finite steps, with the analytic inputs and asymptotic deductions documented separately.

**第四轮进展**　记 $X=n^2+2n-1$，$r_3$ 为 $(n^2,n^2+2n)$ 中至多含三个质因子（计重数）的整数个数。本轮在外部显式线性筛等估计下得到以下数量下界。详见 [推导与证书说明](SHARED.md)。

| 范围 | 下界 | Lean 条件定理 |
| --- | --- | --- |
| $n^2\ge10^{31}$ | $r_3>1.603\,n/\log X$ | [SharedSieve.from_31](SharedSieve.lean) |
| $n^2\ge10^{40}$ | $r_3>2.468\,n/\log X$ | [SharedSieve.from_40](SharedSieve.lean) |

Lean 已验证[等差数列余项](OddProgression.lean)、[有限分部求和](AbelBound.lean)、[按质因子计数](PrimeColumns.lean)及给定整数证书后的推理。外部解析估计、实数运算到整数证书的衔接仍需纸面证明。两个下界都没有解决勒让德猜想。

For square starts at least $10^{31}$ and $10^{40}$, the fourth round derives respective lower-bound coefficients of 1.603 and 2.468, conditional on external analytic estimates. Lean verifies the finite deductions from the explicit hypotheses. See [the exact statements](SharedSieve.lean) and [the analytic argument](SHARED.md).

**第三轮进展**　设 $n^2\ge10^{31}$，$X=n^2+2n-1$。沿用 Campbell 的计数对象，结合外部显式线性筛估计，本轮推导出区间 $(n^2,n^2+2n)$ 内至多含三个质因子（计重数）的整数个数大于 $1.394\,n/\log X$。Lean 核验了有限计数和从明确前提到下界的推理。解析估计及实数推导尚未完整形式化。详见 [推导、适用范围与复核方法](WEIGHTS.md)。

| 结果 | 前提 | 入口 |
| --- | --- | --- |
| 至多三个质因子的不同整数的计数下界 | 筛后总数、权重损失和尺度等显式条件 | [CountTransfer.lean](CountTransfer.lean) |
| 扩大到 $p<X^{1/3}$ 后的平方因子误差上界 $0.211H^{3/4}$ | $n^2\ge10^{31}$，不依赖数表 | [CubicTail.lean](CubicTail.lean)、[Incidence.lean](Incidence.lean) |
| 不同奇平方自由数的数量至多 $0.415L$ | 各数都不超过整数 $L\ge7257$ | [OddRemainder.lean](OddRemainder.lean) |
| 有限范围内每段至少 3 亿个不同半素数 | 假设相应的有限质数间距上界，范围见[第 6 节](WEIGHTS.md) | [ManyPairs.lean](ManyPairs.lean) |

The third round gives a conditional lower bound for the number of integers with at most three prime factors, counted with multiplicity. Lean checks the combinatorial arguments and the transfer from explicit inequalities. The analytic sieve inputs remain external. The separate bound of 300 million distinct semiprimes per interval assumes finite prime-gap data. These results leave Legendre's conjecture open.

**第二轮进展**　对 Campbell 引理 4.3 的平方起点情形，本仓库把平方因子计数上界的常数从 **0.297 降至 0.206**，并用 Lean 4.24.0 验证。另有一条依赖有限质数间距数据的半素数计数定理。详见 [研究说明与证明索引](SIEVE.md)。

| 结果 | 前提 | 入口 |
| --- | --- | --- |
| 平方因子误差上界 $0.206H^{3/4}$ | $n^2\ge 10^{31}$，不依赖数表 | [SieveTail.lean](SieveTail.lean) |
| 有限范围内每个区间至少 4,700 万个不同半素数 | 假设相应的有限质数间距上界 | [GapCover.lean](GapCover.lean) |
| 模 3 下两种宽度分别有下界 | $q\equiv1\bmod3$ | [SplitSix.lean](SplitSix.lean) |

The second round proves a bound of $0.206H^{3/4}$ for the prime-square sum in [Campbell, Lemma 4.3](https://doi.org/10.1016/j.jnt.2026.07.014) at square starting points, compared with the published coefficient 0.297. The separate semiprime count explicitly assumes a finite prime-gap bound. No claim is made that the coefficient is optimal or that Legendre's conjecture has been resolved.

## 第一轮结果

**已证明**　只知道区间内有多少个质数，也能给出无质数小区间的数量下界。再用上质数避开 3 的倍数这一条件，有些情况下能得到严格更强的下界。两族抽象排列能达到加强后的界。

**尚未解决**　这些结果没有证明每个相邻平方数区间内都有质数。本项目不主张这些引理在文献中首次出现，也没有证明抽象取等排列会在真实质数中无限出现。

This repository proves finite empty-window estimates, equality families for the parity/modulo-three model, and integer second-moment bounds in Lean 4. It makes no claim of priority or of resolving Legendre's conjecture.

## 从 16 和 25 之间的 8 个数看起

区间内的质数是 **17、19、23**。把连续的几个整数叫作一个窗口。没有质数的窗口叫作空窗口。允许窗口重叠。

| 窗口宽度 | 从左到右，每个窗口里的质数个数 | 空窗口 |
| --- | --- | --- |
| 2 | 1，1，1，0，0，1，1 | [20, 21] 和 [21, 22] |
| 4 | 2，1，1，1，1 | 无 |

只要求标记落在奇数上，可以把三个标记放在 19、21、23，此时两种宽度加起来只有 1 个空窗口。但 21 是 3 的倍数。加入模 3 限制后，**无论怎么放，都至少有 2 个空窗口**。这个例子里，真实质数刚好达到下界。

[Bounds.lean](Bounds.lean) 中的 `cells_four` 和 `example_four` 从整除定义验证了这个例子。把表里的 12 个计数合起来，和为 11，平方和为 13。下文的整数修正把 $11^2\le 10\cdot13$ 加强成 $11^2+9=10\cdot13$。

## 1　空窗口下界

取 $n\ge2$，在 $n^2+1,\ldots,n^2+2n$ 中记质数个数为 $m$。用 $E_h$ 表示长度为 $h\ge1$ 的空窗口总数，写 $[x]_+=\max(x,0)$。有

$$
E_h\ge [n-(m+1)\lfloor h/2\rfloor]_+
       +[n+1-(m+1)\lceil h/2\rceil]_+ .
$$

在仅限制标记奇偶性的模型中，**同一种摆法能让所有宽度同时取等**。将标记放在从 1 开始编号的奇数位。必要时翻转整段区间。空白段的长度依次是 $2a,2b_1-1,\ldots,2b_m-1$，其中 $a+\sum b_i=n$ 且 $b_i\ge1$。写 $n=(m+1)q+r$，$0\le r\le m$。取 $a=q$，前 $r$ 个 $b_i$ 取 $q+1$，其余取 $q$ 即可。

- [Windows.lean](Windows.lean) 的 `lower`、`simultaneous` 分别证明下界和同时取等。
- [Squares.lean](Squares.lean) 的 `interval_iff`、`index_unique`、`square_board` 和 `square_lower` 把计数接到实际的质数指示序列上。反向读取时用原数的相反数跟踪模 3 余数。

## 2　两个宽度合起来，模 3 会多限制多少

若 $q\equiv1\pmod3$，令 $W=E_{2q}+E_{2q+2}$。定理 `Squares.square_two_widths` 给出

$$
W\ge 2r+1,\qquad 3W+2\ge6r+2|2r-m|.
$$

Lean 使用两条没有负数的线性不等式表达绝对值。第二个界比第一个界严格更强的条件是 $|2r-m|\ge3$。

**证明要点。** 令 $z$ 依次取 $2a+1,2b_1,\ldots,2b_m$，记 $P(z)$ 为它到闭区间 $[2q,2q+2]$ 的距离。逐项计数得到 $W=2r+1+\sum P(z)$。相邻标记的模 3 余数 $u,v$ 均在 $\{1,2\}$ 中。间距为 $2b$ 时有

$$
2\,|2b-(2q+1)-(v-u)|\le3P(2b).
$$

对相邻间距求和，内部的余数相消。加上两端的空白段，得到 $2|2r-m|\le3\sum P(z)+5$。代回即得结论。详见 `cost_formula`、`step`、`drift` 和 `mod3_sharp`。

下表对任意整数 $t\ge0$ 成立。允许选择首个标记的非零模 3 余数，所有标记都须避开 3 的倍数。

| $n$ | $m$ | $q$ | $r$ | $W$ 的确切最小值 | Lean 定理 |
| --- | --- | --- | --- | --- | --- |
| $6t+9$ | $3t+4$ | 1 | $m$ | $8t+10$ | `rise_minimum` |
| $12t+20$ | $3t+4$ | 4 | 0 | $2t+2$ | `fall_minimum` |

两行分别使绝对值的两个方向取等。每条定理都给出适用于所有合规排列的下界，以及达到下界的显式构造。

## 3　从空窗口数到质数计数的平方和

把一组窗口中的质数个数记为 $c_i$。设共有 $K$ 个窗口，至少 $L$ 个为空，令 $T=K-L$，$S=\sum_i c_i$，$Q=\sum_i c_i^2$。对任意非负整数 $a$，

$$
(2a+1)S\le Q+a(a+1)T .
$$

理由是整数 $c_i$ 不可能严格落在 $a$ 和 $a+1$ 之间，所以 $(c_i-a)(c_i-a-1)\ge0$。只对非零项求和即可。取 $T>0$，写 $S=aT+b$，$0\le b<T$，得到

$$
S^2+b(T-b)\le TQ.
$$

当 $T=0$ 时所有计数均为零。对任意正整数 $p,d$，把有理数比例 $p/d$ 的 Young 不等式与上式结合，还得到

$$
2pdST+d^2b(T-b)\le (p^2T+d^2Q)T .
$$

[Moments.lean](Moments.lean) 的 `table_zero` 和 `values_length` 核对窗口个数和零项个数。`pooled_moment`、[Bounds.lean](Bounds.lean) 的 `pooled_corrected` 将模 3 的下界代入两个宽度拼接后的计数表。`scaled` 保留了余数修正，全程使用自然数运算。

## 4　复制一个假想反例会遇到什么障碍

[Replication.lean](Replication.lean) 单独讨论以下条件命题。假设某个 $n\ge1$ 的相邻平方数开区间没有质数。取正整数 $M$ 为 $2,\ldots,n$ 的任意公倍数，$N=n+kM$。对每个 $s=0,\ldots,2k$，

$$
N^2+sM+1,\ldots,N^2+sM+2n
$$

都在新平方区间内，且全部为合数。原区间内每个数都有一个不超过 $n$ 的非平凡因子，平移量是 $M$ 的倍数，该因子得以保留。

`uniform_obstruction` 同时证明，存在一个固定偏移 $2n<j\le M$，使得所有 $N^2+sM+j$ 都不被 $M$ 的任何大于 1 的因子整除。相邻复制块之间有这样的位置。它仍可能有别的因子，所以这个方法既不能证明该点为质数，也不能推出更多完整的无质数平方区间。

## 如何复验

需要 Lean 4.24.0 和 Lake。仓库固定了工具链版本，只使用 Lean 标准库，构建时将警告视为错误。

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
node check.mjs
node check-sieve.mjs
node check-pairs.mjs
node check-weights.mjs
node check-product.mjs
node check-layers.mjs
node check-overlap.mjs
```

`Audit.lean` 逐一输出 149 条公开定理的公理依赖。检查结果只涉及 `propext`、`Classical.choice` 和 `Quot.sound`。源码不含 `sorry`、`admit`、`native_decide` 或自设公理。

还可以运行 `node check.mjs` 做独立交叉检查。程序逐格枚举 $1\le n\le13$ 的 16,382 种奇数位子集，执行 393,220 次单宽下界检查，另测两个取等族的 202 个样本和 $2\le n\le300$ 的真实平方区间。第二轮脚本检查平方因子计数，第三轮脚本检验半素数构造、奇平方自由数界和有理数区间计算。第四轮增加部分乘积界的有限区间验证，并复核两组新系数。第五轮检验分层计数、区间交叠和短区间放置。有限测试仅用于排查实现错误。

## 文献与适用范围

- [D. Bazzanella, Primes between consecutive squares (2000)](https://iris.polito.it/handle/11583/1397858) 讨论平方区间例外集及其估计。
- [O. Järviniemi, On large differences between consecutive primes, Theorem 3.2](https://arxiv.org/pdf/2212.10965#page=11) 的估计要求区间互不相交。这里的窗口允许重叠，不能直接套用。
- [Claude / Anthropic, More than two thirds of the zeros of the Riemann zeta function are simple and on the critical line, 第 1.2 节 与 Lemma 3.2](https://assets.claude.com/95c246936988e43127bc6b2ceb7077c1dad2d68e.pdf#page=2) 启发了用前两阶矩估计非零项数的做法。这里独立证明整数计数版本，不使用论文的零点分布结论。
- [OpenAI, Numerical certificate for prime gaps at most 186, 第 2.4 节 式 (2.27)](https://cdn.openai.com/pdf/51126fac-1b68-4128-9666-c908bcc16033/short_gaps_numerics.pdf#page=18) 中的有理参数 Young 估计启发了 `scaled`。存在无穷多对小间距质数不能排除个别很大的间距。

**仍缺的关键一步**　当 $m=0$ 时，所有窗口自然为空，第一轮的空窗口不等式仍然相容。要用这些引理证明勒让德猜想，还需要独立的估计来排除这种情形。

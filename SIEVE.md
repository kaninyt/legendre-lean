# 相邻平方数之间的平方因子估计与半素数

本页对应项目的第二轮证明。基准文献为 Peter J. Campbell 的 [On the Existence of Integers with at Most 3 Prime Factors Between Every Pair of Consecutive Squares](https://arxiv.org/abs/2603.10356v2)（[期刊版](https://doi.org/10.1016/j.jnt.2026.07.014)）。

| 结论 | Lean 入口 | 前提 |
| --- | --- | --- |
| 把引理 4.3 在平方起点的常数从 0.297 降到 0.206 | [SieveTail.square_estimate](SieveTail.lean) | $n^2\ge10^{31}$，无需外部数表 |
| 同一上界覆盖完整的相邻平方开区间 | [SieveTail.full_square_estimate](SieveTail.lean) | 同上，按新右端点重算截断值 |
| 有限范围内每段至少 47,000,000 个不同的半素数 | [GapCover.campbell_range、extended_range](GapCover.lean) | 必须假设相应的有限质数间距上界 |
| 两种宽度的空窗口分别有下界 | [SplitSix.square_uniform](SplitSix.lean) | $n\ge2$，$q\equiv1\bmod 3$ |

**范围说明**　0.206 针对一项特定的筛法误差。没有证明勒让德猜想，没有把原论文最终的质因子数上界从 3 降到 2，也没有核验这个常数是否为文献中的最优值。本文给出独立的初等估计和 Lean 证明，未形式化整篇论文。

## 1　要估计哪一个量

Campbell 式 (2.1) 的两个端点都不包括在内。取 $N=n^2$，则 $\mathcal A=(N,N+2n)\cap\mathbb Z$，因此 $H=|\mathcal A|=2n-1$，$X=N+H$。对质数 $p$，令 $\mathcal A_{p^2}$ 是其中能被 $p^2$ 整除的整数集合。考虑

$$
S=\sum_{\substack{p\ \mathrm{prime}\\X^{1/8}\le p<X^{100/317}}}
|\mathcal A_{p^2}|.
$$

一个数若同时被两个不同的质数平方整除，贡献两次。$100/317=1/3.17$。这里统计的是筛法需要控制的重复质因子出现次数。

[原文引理 4.3](https://arxiv.org/pdf/2603.10356v2#page=12) 给出的上界是 $0.297H^{3/4}$。本项目对这些平方起点证明了

$$
S\le 0.206H^{3/4}\qquad(n^2\ge10^{31}).
$$

等价的 Lean 结论为 $(1000S)^4\le206^4 H^3$。常数上界相对减少 $91/297\approx30.64\%$，这个百分比并不衡量实际的 $S$ 变化或猜想的完成度。

- `multiples_eq` 把逐个整数计数与整除商之差相连。
- `cutoffs` 证明质数 $p$ 的范围精确等价于 $X\le p^8$ 且 $p^{317}<X^{100}$，因此没有浮点舍入误差。
- `rounded_estimate` 适用于整数起点 $N\ge10^{31}$ 和满足 $4N\le(H+1)^2$、$H^2\le4N+2H+3$ 的整数长度。
- `square_estimate` 和 `full_square_estimate` 分别使用 $H=2n-1$ 和 $H=2n$。后者包含 $n^2+2n$，与第一轮窗口计数的范围一致。

## 2　为什么可以缩小常数

**第一步，估计可能成为质数的位置。** 只保留不被 $2,3,5,7,11,13,17,19,23$ 整除的数。记任意连续 $k$ 个整数中保留的个数为 $C(k)$，起点任意。[Wheel.lean](Wheel.lean) 证明

$$
223092870\, C(k)\le 36495360\,k+12594153120,
\qquad C(k)\le0.1636k+57.
$$

证明先用 Lean 内核检查前六个质数对应的完整周期 30,030，得到 5,760 个候选位置，并同时验证每个前缀的误差。再用周期性推广到任意长度和任意平移。每添加一个新质数 $p$，扣掉原筛中能被 $p$ 整除的候选数。由于 $p$ 与已有各模数互质，这些数除以 $p$ 后恰好落在同一套旧筛内。这个递推完成对 17、19、23 的处理。

**第二步，把密度界用于递减权重。** 令 $a=\lceil X^{1/8}\rceil$，$b=\lceil X^{100/317}\rceil$，$k=b-a$。每个质数 $p$ 贡献至多 $1+\lfloor H/p^2\rfloor$。令 $v_j=1+\lfloor H/(a+j)^2\rfloor$。把每个前缀的候选数上界乘上对应的 $v_j-v_{j+1}$ 再相加，末项保留最后的权重。这样误差 57 只乘上最大权重一次。

对每个 $p\ge2$ 有

$$
\left\lfloor\frac{H}{p^2}\right\rfloor+
\left\lfloor\frac{H}{p}\right\rfloor
\le\left\lfloor\frac{H}{p-1}\right\rfloor.
$$

从 $p=a$ 起求和，中间项相消。[SieveTail.weighted](SieveTail.lean) 于是给出

$$
10000S\le
1636\left(\left\lfloor\frac H{a-1}\right\rfloor+k\right)
+570000\left(\left\lfloor\frac H{a^2}\right\rfloor+1\right).
$$

**第三步，用整数验证最坏情形。** 记 $T=\lfloor H^{3/4}\rfloor$。[SieveScale.lean](SieveScale.lean) 用幂次比较和整除证明

$$
k\le T/80,\quad
\lfloor H/(a-1)\rfloor\le 1.191T,\quad
1+\lfloor H/a^2\rfloor\le0.000159T.
$$

代入上一行，得到 $10000S\le2059.556T\le2060T$。正式证明使用整数交叉相乘。实际核验不依赖小数计算。

## 3　半素数的条件结论

`Covers B G` 表示每个整数 $0\le u<B$ 都满足 $(u,u+G]$ 中有质数。给定这个假设，若 $0<n\le B$、$G\ge3$，且

$$
Gn^2+kG^2B\le2nB,
$$

则 $(n^2,(n+1)^2)$ 至少有 $k$ 个不同的半素数 $pq$，每个都满足 $p<n<q$。

从 $\lfloor n^2/B\rfloor$ 开始取 $k$ 个不相交、长度为 $G$ 的左开右闭区间，每个取一个质数 $p$。再从 $\lfloor n^2/p\rfloor$ 开始应用一次间距假设得到 $q$。上述不等式保证 $pG\le2n$，所以 $n^2<pq\le n^2+2n$。不同的小质数不能给出相同的乘积。对固定的 $B,G,k$，检验两端的二次不等式即可覆盖中间全部 $n$。

取 $G=1724$ 和 $k=47{,}000{,}000$，Lean 证明以下两条**条件命题**。

| 间距假设的 $B$ | $n$ 的下限 | $n$ 的上限 |
| --- | ---: | ---: |
| $6.8\times10^{19}$ | 70,500,000,000,000 | 78,800,000,000,000,000 |
| $10^{20}$ | 70,500,000,000,000 | 115,930,000,000,000,000 |

两个端点都计入。第一行取自 [Campbell 引理 2.1 的计算输入](https://arxiv.org/pdf/2603.10356v2#page=3)。第二行参考 [Prime Gap List 覆盖范围](https://primegap-list-project.github.io/fully-analyzed/) 与 [最大间距纪录表第 84、85 行](https://pzktupel.de/RecordGaps/GAP01.php)。Lean 检查了从 `Covers` 推出计数下界的每一步，外部数表本身没有在项目内重算或认证。

## 4　把两个宽度分开

沿用 [第一轮](README.md) 的记号，$E_h$ 是宽度 $h$ 的空窗口数，$m$ 是区间内质数个数。若 $n=(m+1)q+r$ 且 $q\equiv1\bmod3$，还可以分别保证

$$
3E_{2q}+2\ge 2(m+r),\qquad
3E_{2q+2}+5+2m\ge4r .
$$

[SplitSix.lean](SplitSix.lean) 先证明了不需要指定商和余数的版本，再应用于实际平方区间。它补充了第一轮的总数下界，给出每个宽度单独受到的限制。

## 复验

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
node check.mjs
node check-sieve.mjs
```

后两个命令可选。独立脚本检验前缀误差、筛选递推、截断点、整除计数、半素数条件中的端点预算和两种宽度的单独下界。它们没有检验整个外部间距记录。

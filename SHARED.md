# 第四轮　相邻平方区间的三殆素数计数

令 $n$ 为正整数，$N=n^2$，$H=2n-1$，$X=N+H$，$L=\log X$，$T=n/L$。对 $\mathcal A=\{N+1,\ldots,X\}$，用 $r_3$ 表示其中至多含三个质因子的整数个数，质因子按重数计算。例如 $12=2^2\cdot3$ 计入，$16=2^4$ 不计入。

| 条件 | 本页在外部解析输入下得到的下界 | Lean 有限推理入口 |
| --- | --- | --- |
| $N\ge10^{31}$ | $r_3>1.603T$ | [SharedSieve.from_31](SharedSieve.lean) |
| $N\ge10^{40}$ | $r_3>2.468T$ | [SharedSieve.from_40](SharedSieve.lean) |

**证明范围**　Lean 检查了给定整数证书如何推出不同整数及其质数乘积见证。第 1 至 4 节在纸面上从显式线性筛等结果推出数值界，第 5 节说明如何把它们转换成 Lean 证书。实对数、积分、外部筛法定理以及这项证书的普遍存在性尚未在 Lean 中证明。下文两个范围都不使用有限质数间距表。

[上一轮](WEIGHTS.md) 在第一个范围得到 $1.394T$。本轮改进了三处估计。上下筛保留同一个乘积因子，取差后才用下界。素数倒数和改用已有的乘积估计。线性筛误差项乘以权重后再取上界。第二个范围还用了更小的乘积误差和不同的下筛水平。

## 1　记号与输入

沿用 [WEIGHTS 第 1、2 节](WEIGHTS.md)。令 $z=X^{1/8}$，$y=X^{1/3}$。从 $\mathcal A$ 中的奇数开始筛，剩下的集合 $\mathcal S$ 没有小于 $z$ 的质因子。记 $S=|\mathcal S|$，$S_p=|\{m\in\mathcal S:p\mid m\}|$，并令

$$
u_p=\frac{\log p}{L},\qquad w(u)=1-3u,\qquad
U=\sum_{z\le p<y}w(u_p) S_p,\qquad
R=\sum_{z\le p<y}|\{m\in\mathcal S:p^2\mid m\}|.
$$

所有 $p$ 均为质数。由 [Richert](Richert.lean) 的逐行计数及 [Incidence](Incidence.lean) 的平方因子计数，

$$
r_3\ge S-U-\tfrac23 R,\qquad R\le0.211H^{3/4}.
$$

本轮用到的外部结果如下。

- [Bordignon、Johnston、Starichkova，定理 6、表 1](https://arxiv.org/pdf/2207.09452#page=4) 给出上下线性筛。筛集取所有奇质数，排除集为空，$Q=1$，$g(d)=1/d$。表中 $1/\varepsilon$ 取不超过实际值的 800 和 2000 两行。
- [Campbell，期刊版引理 2.3、2.4、2.5](https://doi.org/10.1016/j.jnt.2026.07.014) 给出所用的筛函数、Mertens 乘积下界和部分乘积估计。$z\ge10^5$ 的较强估计见 [Johnston 等，引理 3.4，式 (3.9)](https://arxiv.org/pdf/2601.15564#page=7)。对 $1<u<3$，奇质数乘积取 $u=3$ 即可。
- [OddProgression](OddProgression.lean) 证明步长与 $d$ 互素时，长度 $m$ 的等差数列里 $d$ 的倍数个数与 $m/d$ 相差严格小于 1。步长分别为 $2$ 和 $2p$。筛除数来自小于 $z$ 的奇质数的无重复乘积，故满足互素性。[OddRemainder](OddRemainder.lean) 对不同奇平方自由数的个数给出 $0.415$ 的界。合起来，水平 $D_0\ge z>7498$ 的绝对余项和至多 $bD_0$，$b=0.415$。取公共分母消去除法，见 `common_multiple`、`exact_summand`、`odd_bound`、`odd_multiples_bound`。

参数采用下表，$s$ 是下筛的水平指数，$C_1,C_2$ 是上筛、下筛的误差常数。

| $N$ 下限 | $s$ | $\varepsilon$ | $C_1$ | $C_2$ |
| --- | ---: | ---: | ---: | ---: |
| $10^{31}$ | 3.44 | 0.00113 | 115 | 116 |
| $10^{40}$ | 3.50 | 0.00028 | 109 | 110 |

## 2　同一乘积先保留到相减

令 $\delta=10^{-14}$，$\rho_0=1+\delta$，于是 $1/n\le\delta$，$\sqrt X/n\le\rho_0$。记欧拉常数为 $\gamma$，设

$$
P=\frac{Le^\gamma}{16}V_{\rm odd}(z),\qquad
V_{\rm odd}(z)=2\prod_{p<z}(1-1/p),\qquad
P>1-32/L^2.
$$

奇数的个数至少为 $n-1$。在水平 $D_0=z^s$ 使用下筛，$3\le s\le4$，得到

$$
S/T\ge PF-A,\qquad
F=16(1-\delta)\frac{2\log(s-1)-3\varepsilon C_2 e^{2-s-\gamma}}s,\qquad
A=b\rho_0 L X^{s/8-1/2}.
$$

对每个 $z\le p<y$ 取 $D_p=X^{11/24}/p$，$s_p=\log D_p/\log z=11/3-8u_p$。有 $D_p>z$ 和 $1<s_p\le8/3$。用奇数中 $p$ 的倍数至多 $n/p+1$ 个，以及上筛函数 $2e^\gamma/s_p$，得

$$
S_p\le \frac{16P}{L}(n/p+1)\big(2/s_p+c\,e^2h(s_p)\big)
       +bX^{11/24}/p,\qquad c=\varepsilon C_1 e^{-\gamma}.
$$

此处 $e^2h(s_p)=1$ 当 $s_p\le2$，否则为 $e^{2-s_p}$。注意 $w(u_p)=3(s_p-1)/8$。当 $s_p\ge2$ 时 $e^{s_p-2}\ge s_p-1$，因此

$$
w(u_p)e^2h(s_p)\le k(u_p),\qquad
k(u)=\min(3/8,w(u)).
$$

令 $j(u)=w(u)/(11/24-u)$。在 $[1/8,1/3]$ 上，$w,j,k$ 非负且递减或不增，左端点值分别为 $5/8,15/8,3/8$。在有理网格上相应的代数不等式及单调性见 [AbelBound.lean](AbelBound.lean)。上式中 $n/p$ 项保留这三个权重，$+1$ 项则用 $w\le5/8$ 和 $e^2h\le1$。

## 3　用部分乘积估计控制每个前缀

对任意 $z\le x\le y$，由 $1/p\le-\log(1-1/p)$ 和第 1 节的部分乘积估计，

$$
\sum_{z\le p<x}\frac1p
\le\log\prod_{z\le p<x}(1-1/p)^{-1}
\le \log\frac{\log x}{\log z}+\varepsilon.
$$

取 $x$ 从右侧趋向一个质数，可把该质数计入前缀。对任意非负不增权 $g$，分部求和给出

$$
\sum_{z\le p<y}g(u_p)/p\le
\int_{1/8}^{1/3}g(u)\frac{du}{u}+\varepsilon g(1/8).
$$

具体地，依次令 $u_i=\log p_i/L$，$u_0=1/8$。对照质量取 $\log(u_i/u_{i-1})$，用右端点 $g(u_i)$ 得到积分下和。每个前缀的误差上界只需在首项计入一次，有限求和见 `AbelBound.weighted`。对 $w,j,k$，分别得到

$$
C=\log(8/3)-5/8+5\varepsilon/8,\qquad
J=\tfrac{15}{11}\log(8/3)+15\varepsilon/8,
$$

$$
I=\tfrac38\log(5/3)+\log(8/5)-3/8+3\varepsilon/8.
$$

其中 $k$ 在 $u=5/24$ 处换支。对 $+1$ 项用质数个数至多 $y$，有

$$
U/T\le PG+B,\quad
G=4J+16cI+10\rho_0 X^{-1/6}(2+c),\qquad
B=b\rho_0 L X^{-1/24}C.
$$

因此只要 $F>G$，下界便为

$$
r_3/T\ge (1-32/L^2)(F-G)-A-B-\tfrac23 R_0,\qquad
R_0=0.211\cdot 2^{3/4}\rho_0 L X^{-1/8}.
$$

这里 $R_0$ 同时控制 $0.211H^{3/4}/T$。先对 $PF-PG$ 做减法，避免对同一个 $P$ 采用两个相反方向的近似。

## 4　严格数值检查

在每个范围内，$F$ 固定，$G$ 递减，$1-32/L^2$ 递增。对 $A,B,R_0$ 中的 $L e^{-qL}$，均有 $qL>1$，故它们递减。只需在 $L=31\log10$ 或 $40\log10$ 确认 $F>G$ 和下界。[check-weights.mjs](check-weights.mjs) 沿用上一轮的有理区间算法，将指数运算的检查范围扩展到 $[0,16]$。从第 121 项起后续比值至多 $16/122<1/2$，两倍首个省略项足以盖住尾项。

| $N$ 下限 | $P$ 下界 | $F$ 下界 | $G$ 上界 | $A$ 上界 | $B$ 上界 | $R_0$ 上界 | 代入左侧各项所得下界 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $10^{31}$ | 0.9937 | 8.0543 | 5.6937 | 0.2003 | 0.5396 | 0.0034 | 1.60356 |
| $10^{40}$ | 0.9962 | 8.3245 | 5.4307 | 0.1209 | 0.2932 | 0.0004 | 2.46843 |

另用 [check-product.mjs](check-product.mjs) 检查全部 $7080\le x\le100000$、$3\le u\le x$ 的乘积条件。非空质数区间的左端可取首个质数，右端取 7080 或末个质数的右极限。用前缀最大值代替枚举全部端点对。9,591 个奇质数、8,684 个末端分支给出的最大相对超额上确界约为 $0.001126668082$，发生在 $u=7451$、$x\downarrow7759$。这项独立计算只核对有限段，$x\ge10^5$ 仍引用外部乘积界。两个脚本均不属于 Lean 内核证明。

## 5　从实数公式到整数证书

这是条件定理与外部输入的衔接说明。以下均固定一个 $n$，所以行数和质数个数有限。取正整数 $M$，令 $D=M^2$，$t=\lceil DT\rceil$，$v=\lfloor DTP\rfloor$。每行是 $\mathcal S$ 中一个数按不同质因子分组的分解，各重数为正。`Richert.rounded_loss` 提供整数损失 $\lceil D(1-3\log p/L)_+\rceil$ 及相应幂证书。`SharedSieve.Sample` 检查所需的表示条件。

[PrimeColumns.lean](PrimeColumns.lean) 的 `column_le` 用每行中质因子互异和整除关系，将每列总损失控制为该质数的单价乘以 $S_p$。`charge` 负责把各列累加，未假设总损失已经满足目标上界。下面给出 `Envelope` 各字段在实数推导中的取法。

令 $Y=10^4$，并设

$$
Q(u)=Y\,[PT(4j(u)+16c\,k(u))+bX^{11/24}w(u)],
\qquad Z=Y\,(10P/L)(2+c).
$$

第 2 节的逐质数上筛式给出 $Yw(u_p)S_p\le Q(u_p)/p+Z$。按 $p_i$ 递增排列，对照以下字段。

| 字段 | 取值 |
| --- | --- |
| `pos`、`actual`、`refMass` | $p_i,\ \lceil M/p_i\rceil,\ \lceil M\log(u_i/u_{i-1})\rceil$ |
| `E`、`W` | $\lceil M\varepsilon\rceil+$ 列数，$\lceil M Q(1/8)\rceil$ |
| `w`、`extra` | $\lceil M Q(u_i)\rceil,\ \lceil DZ\rceil+Y S_{p_i}$ |
| `rate` | 每个质因子的整数损失，$p\ge y$ 时为零 |

`E` 多出的列数覆盖每个前缀的整数舍入。`extra` 的 $YS_{p_i}$ 覆盖单价的上取整。`localBound` 因此直接来自逐质数上筛式。`budget` 除以 $YD$ 后，在 $M\to\infty$ 时趋向

$$
\frac{1}{Y}\left(\sum_i Q(u_i)\log(u_i/u_{i-1})
+\varepsilon Q(1/8)+\sum_i Z\right)\le T(PG+B).
$$

有限项的取整损失在该极限下消失。第 4 节各阈值都留有严格余量，因此存在充分大的 $M$ 使整数接口中的不等式同时成立。例如第一行要求

$$
9937t\le10000v,\qquad
80543v\le10000DS+2003t,\qquad
\mathrm{budget}\le56937v+5396t.
$$

平方项由 $(2110D)^4H^3\le(34t)^4$ 控制，第二行将 34 换成 4。`SharedSieve.finish` 实际调用分部求和、平方因子和、权重计数及乘积提取证明，输出互不相同的整数列表，每个数都有一至三个质因子的见证。最后使用 $t\ge DT$。

## 6　研究边界与复验

[Campbell](https://doi.org/10.1016/j.jnt.2026.07.014) 的目标是对所有正整数 $n$ 证明存在性，式 (4.11) 后给出的 $0.0249$ 是证明中的一个显式系数。文中还回顾了陈景润对充分大 $n$ 存在至多两个质因子的整数的结果。本轮只讨论明确起点之后的三殆素数数量。没有证明勒让德猜想，没有把质因子数从三降至二，亦未确定这里的系数是首创或最优。

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
node check-product.mjs
node check-weights.mjs
```

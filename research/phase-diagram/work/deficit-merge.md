# 逐层合并

模块五的核心：$n^{Cd}$ 精度的逐层合并，以及由它得到的零场累积量界。纸面证明，尚无 Lean。来源 `P/branching.md` (2)（$h=0$）、`P/degreebound.md` (3)、`P/bulk.md` (1)–(5)、`slow/fold.md` (5)、(6)。

## 结论

* **合并定理（定理 A）** 对任意位置成立，不需要直径条件。直径只在计数（定理 B）中使用。
* $h=0$ 时误差项已被主项吸收，因此不出现 $A$。把 $K$ 取为 $\lceil(24+8A)d/\varepsilon\rceil$，误差部分另有 $n^{-Ad}$，这里用不到。
* 原页的三处账目换成更简单的做法：平均不作卷积（引理 8）；容量由一个乘积势函数记录（引理 7）；分支总数至多 $\prod_C(|C|-1)!$（引理 6）。
* 二、三阶核的逐点界也由定理 A 得到，不需要 `cascade/tree.md` 和 `symmetric/chart.md`。
* 额外插入 $Z$ 从不移动、从不合并，定理 A 对它无条件成立。计数只在 $Z$ 支在小盒内时成立，半空间上的 $Z$ 不行（第六节末）。

## 一、约定与输入

$|\cdot|$ 是最大模。$\mathcal D=\{e_1,e_2,e_3,e_i\pm e_j\}$ 共九个方向，$|a\cdot y|\le2|y|$。$\tau_z$ 是平移。$\|\cdot\|_p$ 是 $L^p(\nu)$ 范数。

**尺度资料** $(L,\beta,\rho)$：$L\ge1$，$\beta>0$，$1\le\rho\le5/4$，$B(s)=\beta(L/s)^\rho$（$1\le s\le L$）。对纪录 $R$ 和 $1\le L\le R$ 取 $\beta=b_R(R/L)^\rho$，此时 $B(s)=b_R(R/s)^\rho$ 与 $L$ 无关。

**参数。** 整数 $n\ge n_0$，标签数 $d\le n$，$0<\varepsilon\le\frac1{10}$，
$$
 M=n^{20},\quad s_0=1,\ s_j=M^j,\quad u_j=s_{j-1},\quad v_j=M^{10}s_j(L/s_j)^\varepsilon,\quad V_j=Mv_j,\quad K=\lceil24d/\varepsilon\rceil .
$$
$n_0$ 依赖 $\varepsilon$ 和下列输入的常数。第二至五节的 $C$ 只依赖 (P6) 的指数和 $\epsilon_0$。

**输入。**

* **(P1)** $\nu$ 平移不变，$\mathbb Eq_x=0$，$|q_x|\le1$。
* **(P2)** 若 $F$ 是有限个 $q_i$ 的函数，$\mathbb EF=0$，只改变第 $i$ 个值时 $|\Delta F|\le w_i|\Delta q_i|$，则 $\|F\|_p\le2\|\sum w_iq_i\|_p$，$p\ge2$。
* **(P3)** $v\ge0$ 有限支时 $\|\sum v_xq_x\|_p\le C_1p\,(\sum\sum v_xv_y\operatorname{Cov}(q_x,q_y))^{1/2}$，$p\ge2$。
* **(P4)** $0\le\operatorname{Cov}(q_x,q_y)\le C_1B(|x-y|\vee1)^2$（$|x-y|\le L$），$\le C_1\beta^2$（$|x-y|>L$）。
* **(P5)** （`separated`，有界形式）$a\in\mathcal D$，$F$ 有界，支在 $x$ 的半径 $h$ 盒内；$G_k$ 有界，$a\cdot\operatorname{supp}G_k$ **整个**在 $(-\infty,a\cdot x-b]$ 或 $[a\cdot x+b,\infty)$ 中；$\gamma$ 支在 $[-s,s]^3\cap(2\mathbb Z)^3$，对次数 $<l$ 的多项式总量为零；$h+s\le c_0b$。则
 $$\Bigl|\mathbb E\Bigl[\sum_z\gamma(z)\tau_zF\prod_kG_k\Bigr]\Bigr|\le\|\gamma\|_1\Bigl(\frac{C_1ls}{b}\Bigr)^{l/2}\|F\|_\infty\prod_k\|G_k\|_\infty .$$
 $G_k$ 的支撑可以无限。须写成单侧读数之积，因为证明是转移算子的复合，对两侧的一般联合函数不成立。
* **(P6)** （`smoothing`）$K^4\le s$ 时有 $[-s,s]^3\cap(2\mathbb Z)^3$ 上的实权 $\omega_s$，对次数 $<K$ 的 $P$ 有 $\sum\omega_sP=P(0)$，且 $\|\omega_s\|_1+s^3\|\omega_s\|_\infty\le\Lambda:=C_1K^{C}$。不需要变差界。

(P4) 由纪录得到：$\operatorname{Cov}(q_x,q_y)\le Cb_{|x-y|}^2$，$b$ 不增，$b_l\le C_0(R/l)^\rho b_R$。重合时用 $1\le b_1^{-2}(C_0R^\rho b_R)^2$，所以 $C_1$ 依赖 $b_1$ 和 $C_0$。$\eta$ 在本节只需 $\rho\le5/4$。

计数用到模块四的三条，形式如下。

* **(RP)** （`rank_pair`）$\mathcal V$ 有限，$\mathcal I\subset\mathcal V$。每个 $i\in\mathcal I$、$a\in\mathcal D$ 指定 $\pi(i,a)\in(\mathcal V\setminus i)\cup\{*\}$。在 $\mathbb R^{3\mathcal V}$ 上取 $\ell_{i,a}=a\cdot x_i-a\cdot x_{\pi(i,a)}$，$\pi=*$ 时取 $a\cdot x_i$。设对 $i\in\mathcal I$、$k\in\mathcal V$，方向集 $\{a:\pi(i,a)=k\}$，在 $k\in\mathcal I$ 时并上 $\{a:\pi(k,a)=i\}$，张成至多二维。则全体 $\ell_{i,a}$ 的秩 $\ge(2+\epsilon_0)|\mathcal I|$，$\epsilon_0>0$ 绝对。对 $*$ 不设条件：把它拆成每个 $(i,a)$ 一枚的外部顶点，线性部分取零，即化为原页的 (1)。
* **(PS)** （`position_sum`）$\mathcal L$ 是 $(\mathbb Z^3)^N$ 上有限个仿射式，线性部分系数属于 $\{0,\pm1\}$，常数任意。$r(w)$ 是满足 $|\ell(x)|\le w$ 的各式线性部分的秩，$\mathcal R=\int_1^Lr\,dw/w$。对 $\alpha<1$ 和边长至多 $C_5L$ 的盒 $Q_i$，$\sum_{x\in\prod Q_i}e^{\alpha\mathcal R(x)}\le(C_\alpha(1+|\mathcal L|))^{CN}L^{3N}$。
* **(LC)** （`layer_charge`）见引理 13，须取带附加项 $\theta_j$ 的抽象形式。

## 二、局部读数

**读数** $F$ 指有限个 $q_i$ 的函数，带包络 $w$（(P2) 的意义）和支撑。$\operatorname{Lip}F\le a$ 表示 $\sum w_i\le a$。对有限权 $\theta$ 记 $\theta F=\sum_z\theta(z)\tau_zF$。

**引理 1（平均的矩）。** $\mathbb EF=0$，$\operatorname{Lip}F\le a$，$\theta$ 支在 $[-s,s]^3$，$1\le s\le L$，$\|\theta\|_1+s^3\|\theta\|_\infty\le\Lambda$。则 $\mathbb E\,\theta F=0$，$\operatorname{Lip}\theta F\le\Lambda a$，$\|\theta F\|_p\le C_2\Lambda\,p\,a\,B(s)$。另有 $\|q_x\|_p\le C_2pB(1)$。$C_2\ge1$ 只依赖 $C_1$。

*证明。* 包络取 $|\theta|*w$，总量至多 $\Lambda a$。由 (P2)、三角不等式和 (P3)，
$$
 \|\theta F\|_p\le2\sum_kw_k\Bigl\|\sum_z|\theta(z)|q_{k+z}\Bigr\|_p\le2C_1pa\Bigl(\|\theta\|_1\|\theta\|_\infty\sum_{|z|\le2s}\operatorname{Cov}(q_0,q_z)\Bigr)^{1/2}.
$$
最后的和按球层 $|z|=m$ 相加，层内至多 $26m^2$ 点。$m\le L$ 给 $C\beta^2L^{2\rho}\bigl(1+\sum_{m\le2s}m^{2-2\rho}\bigr)\le C\beta^2L^{2\rho}s^{3-2\rho}=Cs^3B(s)^2$，因为 $3-2\rho\ge\frac12$。$m>L$ 给 $Cs^3\beta^2\le Cs^3B(s)^2$。∎

**引理 2（尾部）。** $\|F\|_p\le pH$ 对 $p\ge2$ 成立，$\tau\ge2\mathrm e$，$1\le m\le d$。则 $\|F\mathbf 1_{|F|>\tau H}\|_{2m}\le4dH\mathrm e^{-\tau/(4\mathrm ed)}$。

*证明。* $\mathbb P(|F|>\tau H)\le(p/\tau)^p$，取 $p=\tau/\mathrm e$ 得 $\mathrm e^{-\tau/\mathrm e}$。再用 $\|F\mathbf 1\|_{2m}\le\|F\|_{4m}\mathbb P^{1/4m}$。∎

**引理 3（累积量）。**

1. $|\operatorname{cum}(G_1,\dots,G_m)|\le m^m\prod\|G_i\|_m$。另有一枚 $Z$ 时，$|\operatorname{cum}(Z,G_1,\dots,G_m)|\le(m+1)^{m+1}\|Z\|_2\prod\|G_i\|_{2m}$。
2. $F,G$ 中心化，$J$ 是非空的一批变量，则
$$
 \operatorname{cum}(F,G,J)=\operatorname{cum}(FG-\mathbb EFG,J)-\sum_{\substack{U\sqcup V=J\\U,V\ne\varnothing}}\operatorname{cum}(F,U)\operatorname{cum}(G,V).
$$
和取遍有序对 $(U,V)$，共 $2^{|J|}-2$ 项。

*证明。* 1：分拆公式和 Hölder。系数和 $\sum_\pi(|\pi|-1)!$ 不超过有序分拆数，后者单射到 $[m]\to[m]$ 的映射。2：$\operatorname{cum}(FG,J)$ 等于 $\operatorname{cum}(F,G,J)$ 加上全部 $\operatorname{cum}(F,U)\operatorname{cum}(G,V)$，$U$ 或 $V$ 为空的项为零；$J\ne\varnothing$ 时减常数不改变累积量。∎

**引理 4（无界读数的分离）。** 在 (P5) 的几何下，设 $\|F\|_p\le pH_0$，$\|G_k\|_p\le pH_k$（$p\ge2$），$G_k$ 连同 $F$ 至多 $d$ 枚，另可乘一枚 $\|Z\|_2\le1$、支撑同样单侧的 $Z$。记 $\mathsf g=(C_1ls/b)^{l/2}\le\mathrm e^{-1}$。则
$$
 \Bigl|\mathbb E\Bigl[Z\,\gamma F\prod_kG_k\Bigr]\Bigr|\le\|\gamma\|_1(48d^2)^d\,\mathsf g^{1/4}\,H_0\prod_kH_k .
$$

*证明。* 取 $\tau=4\mathrm ed\log(1/\mathsf g)$，每枚读数写成 $F\mathbf 1_{|F|\le\tau H}$ 与余部之和。截断与平移交换。逐枚望远镜，每项恰有一枚余部，由引理 2 和 Hölder（$Z$ 取二阶，其余 $2m$ 阶），合计至多 $\|\gamma\|_1d(4d)^d\mathsf g\prod H$。余下各枚有界。$Z$ 在 $\mathsf g^{-1/2}$ 处截断，$\mathbb E|Z|\mathbf 1_{|Z|>\mathsf g^{-1/2}}\le\mathsf g^{1/2}$，这一部分至多 $\|\gamma\|_1\mathsf g^{1/2}\tau^d\prod H$。主项由 (P5) 至多 $\|\gamma\|_1\mathsf g\cdot\mathsf g^{-1/2}\tau^d\prod H$。最后用 $x^d\mathrm e^{-x/4}\le(4d/\mathrm e)^d$，$x=\log(1/\mathsf g)$，得 $\tau^d\mathsf g^{1/2}\le(16d^2)^d\mathsf g^{1/4}$。∎

一次截断就够，不需要原页的幅度分层和几何平均。

## 三、组合状态

固定位置 $x_1,\dots,x_d$。$*$ 表示额外插入，可以没有。固定标签上的一个对称关系 $\sim$，表示允许合并的对；本页取全部对，模块六、七可取「同侧」。

**状态** $\mathfrak s=(\mathcal C,r,e)$：$\mathcal C$ 是 $[d]\sqcup\{*\}$ 中一族不交子集（活跃块），每块至少两枚；$r:[d]\to\mathbb N$ 是每枚标签最后更新的层；$e_j$ 是第 $j$ 层登记的边数。块中的标签称为活跃，其余已退出。初态：$\mathcal C=\mathcal D_0$，$r=0$，$e=0$。

**第 $j$ 层的近对步。** 若某块含标签 $f\sim g$，$|x_f-x_g|\le s_j$，按固定次序取第一个这样的 $(C,\{f,g\})$，约定 $r_f\le r_g$，相等时按编号。令 $e_j$ 加一，$J=C\setminus\{f,g\}$，后继为下列之一：

* $J=\varnothing$：删去 $C$，两枚都退出。
* $J\ne\varnothing$，合并：$C$ 换成 $C\setminus\{f\}$，$f$ 退出。
* $J\ne\varnothing$，拆分：对每个 $U\sqcup V=J$，$U,V\ne\varnothing$，$C$ 换成 $U\cup\{f\}$ 和 $V\cup\{g\}$。

近对步把 $\sum_C(|C|-1)$ 恰好减一，故每层有限步后没有近对。

**第 $j$ 层的更新。** 近对处理完后，对每枚活跃标签 $i\in C$，若有 $a\in\mathcal D$ 使 $|a\cdot(x_i-x_k)|\ge v_j$ 对 $C$ 中其余标签成立，并且在 $*\in C$ 时 $a\cdot\operatorname{supp}Z$ 整个在 $a\cdot x_i$ 的一侧、相距至少 $v_j$，则令 $r_i=j$。更新不改变 $\mathcal C$，所以各枚的判据互不影响。

**节点** $(t,\mathfrak s)$，$0\le t\le J$：$\mathfrak s$ 由初态做完前 $t$ 层，在 $t<J$ 时再做第 $t+1$ 层的若干近对步得到。节点处 $r_i\le t$。对给定 $J$ 取
$$
 \mathcal W(t,\mathfrak s)=M^{\rho\sum_i(t-r_i)}\prod_j(L/s_j)^{\varepsilon e_j},\qquad W_*=\max_{\text{节点}}\mathcal W .
$$
这是原页的 $W$：$\sum_i(t-r_i)\le\sum_{j\le t}L_j$，$L_j$ 是第 $j$ 层末 $r_i\ne j$ 的标签数。Lean 中不必取最大值，只需以「$\mathcal W\le Z_0$ 于全部可达节点」为前提。

**引理 5（登记边）。** 记 $c(w)=d-{}$（位置按距离 $\le w$ 连边的分量数）。任何时刻 $\sum_{i\le j}e_i\le c(s_j)$，特别 $\sum e\le d-1$（$d\ge1$）。

*证明。* 设 $\mathsf E$ 为已登记的边 $fg$ 的集合，$\mathcal H$ 为 $[d]\sqcup\{*\}$ 上由 $\mathsf E$ 连同各活跃块（块内两两相连）生成的分拆。三种近对步都保持 $\mathcal H$ 和
$$|\mathsf E|+\sum_{C}(|C|-1)=|\mathcal V|-\#\mathcal H,\qquad\mathcal V=[d]\sqcup\{*\}.$$
初态显然；近对步左边两项各变 $+1,-1$，连通性不变，因为新块加上边 $fg$ 仍连通 $C$。添入一个块至多使分量数减少 $|C|-1$，故 $\#\mathcal H\ge\#\mathsf E\text{-分量}-\sum(|C|-1)$，得 $|\mathsf E|\le|\mathcal V|-\#\mathsf E\text{-分量}$。前 $j$ 层的边长至多 $s_j$，不接触 $*$，因此在第 $j$ 层末得到结论。以后的步不改变 $e_i$（$i\le j$）。∎

**引理 6（分支数）。** 令 $\phi(\mathfrak s)=\prod_C(|C|-1)!$。每个近对步的全部后继满足 $\sum\phi(\text{后继})\le\phi(\mathfrak s)$，且 $\phi\ge1$。

*证明。* 只看块 $C$，$|C|=m$。$m=2$ 时两边都是一。$m\ge3$ 时合并给 $(m-2)!$。$|U|=a$ 的拆分有 $\binom{m-2}a$ 种，各给 $a!\,(m-2-a)!$，乘积为 $(m-2)!$，$a=1,\dots,m-3$。总和 $(m-2)(m-2)!\le(m-1)!$。∎

所以初态以下的分支总权至多 $(d-1)!$，有 $*$ 时至多 $d!$。

## 四、合并定理

**定理 A。** 存在 $C$，对每个 $\varepsilon$ 有 $n_0$，使对 $n\ge n_0$、$1\le d\le n$、任意尺度资料、任意位置、$[d]$（或 $[d]\sqcup\{*\}$）的任意分拆 $\mathcal D_0$（各块至少两枚）和任意满足 $s_J\le L$ 的 $J\ge0$，
$$
 \boxed{\ \Bigl|\prod_{C\in\mathcal D_0}\operatorname{cum}(q_{x_i}:i\in C)\Bigr|\le n^{Cd}\,(L/s_J)^{\rho d}\,\beta^d\,W_*\ }
$$
其中 $*$ 所在的块含 $Z$，$\mathbb EZ=0$，$\|Z\|_2\le1$。若 $s_J\ge L/n^{C'}$，前因子就是 $n^{(C+2C')d}$。

### 装饰

记 $\Lambda_*=C_2\Lambda$，$\Theta=16M\Lambda_*^2$，两者都是 $n^{O(1)}$。每枚活跃标签 $i$ 带有 $(F_i,\theta_i,a_i,m_i)$，实际读数为 $G_i=\theta_iF_i$，另有总系数 $\lambda\in\mathbb R$。所代表的数是 $\operatorname{val}=\lambda\prod_C\operatorname{cum}(G_i:i\in C)$，$G_*=Z$。在第 $j$ 层保持：

* **(V1)** $F_i$ 中心化，$\operatorname{Lip}F_i\le a_i$。
* **(V2)** $\theta_i=\delta_0$，或 $\theta_i=\omega_{s_{r_i}}$ 且 $r_i\ge1$。
* **(V3)** $\|G_i\|_p\le pH_i$（$p\ge2$），$H_i:=a_i\Lambda_*B(s_{r_i})$。
* **(V4)** $m_i\ge1$，$\sum_{\text{活跃}}m_i\le d$。近对阶段 $\operatorname{supp}G_i$ 在 $x_i$ 的半径 $(3m_i-2)s_j$ 内，更新阶段在 $3m_is_j$ 内，且更新前后 $\operatorname{supp}F_i$ 在 $(3m_i-2)s_j$ 内。
* **(V5)** $\mathcal P:=|\lambda|\prod_{\text{活跃}}H_i\le(C_2\Lambda_*)^d\,\Theta^{\sum e}\prod_j(L/s_j)^{\varepsilon e_j}\prod_{i=1}^dB(s_{r_i})$，最后的乘积包括已退出的标签。

初态 $F_i=q_{x_i}$，$\theta_i=\delta_0$，$a_i=C_2$，$m_i=1$，$\lambda=1$。换层时 $3ms_{j-1}\le(3m-2)s_j$，因为 $M\ge3$。

由引理 3，任何时刻 $|\operatorname{val}|\le(Cd^2)^d\mathcal P$。又 $r_i\le j-1$ 时 $B(s_{r_i})=\beta(L/s_j)^\rho M^{\rho(1+(j-1-r_i))}$，而更新只减小 (V5) 的右边，所以在第 $j$ 层的任何时刻
$$
 \mathcal P\le(C_2\Lambda_*\Theta M^2)^d\,\beta^d(L/s_j)^{\rho d}\,W_* .\tag{1}
$$
第 $J$ 层做完后同样成立，用节点 $(J,\mathfrak s)$。

**引理 7（近对步）。** 记 $\tau=M(L/s_j)^\varepsilon$，$T_i=\tau H_i$，$G_i'=\operatorname{clip}_{T_i}G_i-\mathbb E\operatorname{clip}_{T_i}G_i$。则
$$
 \operatorname{val}=\sum_{\text{后继}}(\pm\operatorname{val}')+\mathrm{err},\qquad|\mathrm{err}|\le(Cd^2)^d\,\mathcal P\,\mathrm e^{-\tau/(4\mathrm ed)},
$$
每个后继都有满足 (V1)–(V5) 的装饰。

*证明。* 依次把 $G_f,G_g$ 换成 $G_f',G_g'$。每次差的 $2m$ 阶范数至多 $2\|G\mathbf 1_{|G|>T}\|_{2m}\le8dH\mathrm e^{-\tau/(4\mathrm ed)}$（引理 2），其余各枚至多 $4dH$，由引理 3.1 得误差。换后
$$|G_f'|\le2T_f,\quad\operatorname{Lip}G_f'\le\Lambda a_f,\quad\|G_f'\|_p\le2pH_f ,$$
$g$ 相同。以下新读数一律取 $\theta=\delta_0$，$r$ 不变。

* **末步** $|C|=2$：$\lambda'=\lambda\mathbb E[G_f'G_g']$，$|\lambda'|\le16|\lambda|H_fH_g$。
* **拆分**：$F_f'=G_f'$，$a_f'=2\Lambda_*a_f$，$m_f$ 不变，$g$ 同样处理。$\mathcal P$ 乘 $4\Lambda_*^2$。
* **合并**：$F=G_f'G_g'-\mathbb E[G_f'G_g']$ 放在 $g$ 处，$m=m_f+m_g$，$a=8\tau\Lambda_*^2a_fa_gB(s_{r_f})$。包络总量至多 $2T_f\Lambda a_g+2T_g\Lambda a_f\le4\tau\Lambda_*^2a_fa_gB(s_{r_f})$，这里用 $r_f\le r_g$ 和 $B$ 不增。矩至多 $2\cdot2T_f\cdot2pH_g=p\,aB(s_{r_g})$。新的 $H=8\tau\Lambda_*H_fH_g$。支撑半径至多 $\max\bigl((3m_g-2)s_j,\ s_j+(3m_f-2)s_j\bigr)\le(3m-2)s_j$。

三种情形 $\mathcal P$ 至多乘 $\Theta(L/s_j)^\varepsilon$，恰为 (V5) 右边 $e_j$ 加一的因子，$\prod B(s_{r_i})$ 不变。$|C|\ge3$ 时的恒等式是引理 3.2。∎

这就是「容量重置」的全部内容：每条边付一次 $\Theta$，每枚标签付一次 $\Lambda_*$，退出的标签在 $\prod_iB(s_{r_i})$ 中保留自己的因子。

**引理 8（更新步）。** 若 $i$ 在第 $j$ 层可更新，把 $\theta_i$ 换成 $\omega_{s_j}$，$F_i,a_i,m_i$ 不变，$r_i$ 换成 $j$，则 (V1)–(V5) 保持，$\operatorname{val}$ 的改变至多 $(Cd^3)^{d}(1+\Lambda)\,\mathcal P\,M^{-K}(s_j/L)^{3d}$。

*证明。* (V3) 是引理 1 用于原始的 $F_i$。(V4)：新支撑半径至多 $(3m_i-2)s_j+s_j$。(V5) 因 $B$ 不增。误差用
$$
 \theta F-\omega F=(\delta_0-\omega)(\theta F)-(\delta_0-\theta)(\omega F),\qquad\theta=\theta_i,\ \omega=\omega_{s_j}.
$$
第一项把 $G_i$ 移动至多 $s_j$，矩用旧的 $H_i$。第二项把 $\omega F_i$ 移动至多 $s_{r_i}\le s_j$，矩用 $a_i\Lambda_*B(s_j)\le H_i$；$\theta_i=\delta_0$ 时它为零。两份有号权都对次数 $<K$ 的多项式消失，绝对和至多 $1+\Lambda$。

由累积量的多线性和分拆公式，每个分拆中含 $i$ 的因子用引理 4，取 $l=K$，$b=v_j/2$；其余用 Hölder。几何条件：$3ds_j\cdot2\le v_j/2$，故各枚支撑整个在一侧；$(3d+1)s_j\le c_0v_j/2$。又
$$\frac{2C_1Ks_j}{v_j}\le M^{-9}(s_j/L)^\varepsilon,\qquad\mathsf g^{1/4}\le M^{-9K/8}(s_j/L)^{\varepsilon K/8},\qquad\varepsilon K/8\ge3d.$$
∎

这里从不出现两次平均的矩估计，所以「卷积常数每串只付一次」不再是问题：$F_i$ 上永远只有一次平均。原页用卷积 $\Psi_s$ 和变差界 (3)，结论相同，但要为每串平均另记账。

### 归纳

记
$$
 \mathrm{Err}_j=n^{C_3d}\beta^d(L/s_j)^{\rho d}W_*\bigl[\mathrm e^{-M(L/s_j)^\varepsilon/(4\mathrm ed)}+M^{-K}(s_j/L)^{3d}\bigr],\qquad
 \mathrm{Fin}=n^{C_3d}\beta^d(L/s_J)^{\rho d}W_* ,
$$
$C_3$ 取得使 (1)、引理 7 和引理 8 给出的一步误差至多 $\mathrm{Err}_j$，第 $J$ 层做完后 $|\operatorname{val}|\le\mathrm{Fin}$。余步数 $\mu$：近对阶段为 $\sum_C(|C|-1)+d\le2d$，更新阶段为尚未检查的活跃标签数。

**断言。** 从初态可达的第 $j$ 层装饰状态满足
$$
 |\operatorname{val}|\le\phi(\mathfrak s)\Bigl[\mathrm{Fin}+2d\sum_{j<i\le J}\mathrm{Err}_i+\mu\,\mathrm{Err}_j\Bigr].
$$
对 $(J-j,\mu)$ 按字典序归纳。近对步：$|\operatorname{val}|\le\mathrm{Err}_j+\sum|\operatorname{val}'|$，各后继的余步数至多 $\mu-1$，用引理 6 和 $\phi\ge1$。更新步：$\phi$ 不变，$\mu$ 减一。一层做完转入下一层，新的 $\mu\le2d$。

*定理 A 的证明。* 由 $y^\varepsilon\ge1+\varepsilon\log y$ 和 $\varepsilon M\ge12\mathrm ed^2$，$\mathrm e^{-My^\varepsilon/(4\mathrm ed)}\le y^{-3d}$，$y=L/s_j$。因 $\rho\le5/4$，$\mathrm{Err}_j\le2n^{C_3d}\beta^dW_*(s_j/L)^{d}$。$s_j/L\le M^{j-J}$，几何级数之和至多 $4n^{C_3d}\beta^dW_*\le4\,\mathrm{Fin}$。初态 $\phi\le d!$。∎

$d=2$ 时可直接核对：$D=|x_1-x_2|\ge1$，$V_j<D$ 的层两枚都更新，$s_j\ge D$ 的第一层以末步结束，得 $n^C\beta^2(L/D)^{2\rho+C\varepsilon}$，与 (P4) 相符。

## 四之二、一般形式

镜像矩（[deficit-mirror.md](deficit-mirror.md)）与本页共用下述形式。定理 A 是它的特例：$H=\varnothing$，$\mathcal U$ 只有一点，末态界取引理 3.1 与 (V5)。

**资料。** 有限标签集 $\iota$（$|\iota|=d$），位置 $x$，对称关系 $\sim$，至多一枚固定插入 $Z$。更新判据是位置上的谓词 $\operatorname{free}_j(C,i)$。另有保留集 $H\subset\iota$ 和带实权 $a_u$ 的有限参数集 $\mathcal U$，只有 $F_i$（$i\in H$）可以依赖 $u$。装饰状态 $D=(\mathfrak s,\lambda,F,\theta,a,m)$ 如第四节，所代表的数是
$$
 \operatorname{val}(D)=\sum_{u\in\mathcal U}a_u\,\lambda\prod_C\operatorname{cum}(G_i^u:i\in C).
$$
可达关系与第三节相同，只把更新判据换成 $\operatorname{free}$，「未更新」即 $\neg\operatorname{free}$。

**前提。**

* (G1) 读数类上的包络、截断和引理 1 的矩界。读数不必是 $q$ 的函数。
* (G2) 若 $\operatorname{free}_j(C,i)$，支撑半径如 (V4)，则对每个 $C'\subset C\setminus\{i\}$、有界读数和消去次数 $<K$ 多项式的 $\gamma$，
$$\Bigl|\mathbb E\Bigl[\gamma F_i\prod_{k\in C'}G_k\,(Z)\Bigr]\Bigr|\le\|\gamma\|_1\,\mathsf g_j\,\|F_i\|_\infty\prod\|G_k\|_\infty .$$
* (G3) 任何可达状态的近对都不含 $H$ 的标签，$\operatorname{free}$ 不依赖 $u$。
* (G4) $\mathcal W\le Z_0$ 于全部可达节点。
* (G5) 第 $J$ 层做完后，满足 (V1)–(V5) 且 $F_i=F_i^{\text{初}}$（$i\in H$）的每个装饰状态都有 $|\operatorname{val}(D)|\le T$。

**结论。** 对第 $j_0$ 层满足 (V1)–(V5) 的任意初态 $D_0$，
$$
 |\operatorname{val}(D_0)|\le\phi(\mathfrak s_0)\Bigl[T+2d\sum_u|a_u|\sum_{j_0<j\le J}\mathrm{Err}_j\Bigr],
$$
$\mathrm{Err}_j$ 中的 $M^{-K}(s_j/L)^{3d}$ 换成 $\mathsf g_j^{1/4}$。

*证明。* 第四节逐字适用。引理 7 只动不在 $H$ 中的两枚，$\lambda'$、截断和误差都不依赖 $u$；引理 8 对每个 $u$ 用同一份权。两步都对 $\operatorname{val}$ 线性，误差多付 $\sum_u|a_u|$。最后一层不再取引理 3.1，改用 (G5)。∎

末态界作为前提，所以可以分段使用：前一段的 (G5) 由后一段的结论给出，后一段可换用另一个 $\sim$ 和另一个 $\operatorname{free}$。历史的性质一律对可达关系归纳，不进入定理。

## 五、计数

以下 $\sim$ 取全部对。$T\subset[d]$ 是例外标签，$t_0=|T|$。设 $x_{i,1}\in[\alpha,\alpha+C_5wL]$（$i\notin T$），$1/L\le w\le1$，$C_5\ge1$ 固定，$n_0$ 可依赖它。$T=\varnothing$、$w=1$ 即无薄层的情形。若有 $*$，设 $\operatorname{supp}Z$ 在 $z$ 的半径 $M$ 盒内。仿射表
$$
 \mathcal L=\{a\cdot(x_i-x_k)\}\cup\{x_{i,1}-\alpha:i\notin T\}\cup\{a\cdot(x_i-z)\},\qquad a\in\mathcal D,\ i\ne k,
$$
$r_*(y)$ 为 $|\ell(x)|\le y$ 的各式线性部分的秩，$\mathcal R_*=\int_1^Lr_*(y)\,dy/y$。总有 $3c(y)\le r_*(y)\le3d$。

**定理 B。** 存在绝对的 $\kappa,\varepsilon,\eta_1>0$ 和 $C$。设 $1\le\rho\le1+\eta_1$，$J$ 是满足 $s_J\le g$ 的最大整数，$L/n^2\le g\le L$，$\mathcal D_0$ 的每块**直径至少 $g$ 或含 $*$**。则每个节点满足
$$
 \boxed{\ 2\log\mathcal W+\Bigl(\frac d8-3t_0\Bigr)\log\frac1w\le(1-\kappa)\mathcal R_*(x)+Cd\log n\ }
$$
每枚标签在平方中计两次费用，已包含在左边的 $2\log\mathcal W$ 中。

固定一层 $j\le J$。**簇**是尺度 $u_j$ 的分量，**稳定簇**在尺度 $V_j$ 仍是一个分量。记 $c_j=c(u_j)$，$\delta_j=c(V_j)-c(u_j)$，$g_j$ 为大小至少四的簇数，$b_j$ 为大小至多三、稳定、并且在第 $j$ 层末没有标签满足 $r_i=j$ 的簇数。

**引理 9（跨越保持）。** $S\subset[d]$，已登记的边都不连接 $S$ 与 $S^c$。若初始某块同时碰到 $S$ 和 $([d]\sqcup\{*\})\setminus S$，则当前也有这样的活跃块。

*证明。* 只有被处理的块 $C$ 需要看，$f,g$ 同在 $S$ 或同在补集。末步的块不跨越。合并留下 $g$，与 $f$ 同侧。拆分时 $C$ 在对侧有一枚，它落在 $U$ 或 $V$ 中，而两份各含一枚与 $f,g$ 同侧的标签。∎

**引理 10（伙伴）。** 设 $\mathcal Q$ 是第 $j$ 层末计入 $b_j$ 的簇。则有 $i\in\mathcal Q$，对每个 $a\in\mathcal D$ 有伙伴 $\pi(a)$：或为另一簇的一枚标签 $k$，$|a\cdot(x_i-x_k)|<v_j$；或为 $*$，$|a\cdot(x_i-z)|\le V_j$。并且：

1. 对任一簇 $\mathcal Q'\ne\mathcal Q$，伙伴在 $\mathcal Q'$ 中的方向，在 $\mathcal Q'$ 也计入 $b_j$ 时并上它选中 $\mathcal Q$ 的方向，张成至多二维。
2. 若 $s_j\ge wL$，$\mathcal Q\cap T=\mathcal Q'\cap T=\varnothing$，则 $e_2,e_3,e_2+e_3$ 中至多一个方向的伙伴在 $\mathcal Q'$ 中。

*证明。* 已登记的边长至多 $s_j<V_j$，$\mathcal Q$ 稳定，故没有边穿出 $\mathcal Q$。$\operatorname{diam}\mathcal Q\le2u_j<s_J\le g$（$M>2$），所以碰到 $\mathcal Q$ 的初始块跨越 $\mathcal Q$，含 $*$ 的块自然跨越。由引理 9，$\mathcal Q$ 中有活跃的 $i$，在块 $C$ 中。$r_i\ne j$，所以 $i$ 不满足更新判据，每个方向都有 $C$ 中的阻挡。阻挡者若为标签，则不在 $\mathcal Q$ 中，否则它与 $i$ 相距至多 $2u_j\le s_j$，是未处理的近对。阻挡者若为 $*$，因 $a\cdot\operatorname{supp}Z$ 的长度至多 $4M<2v_j$，必有一点与 $a\cdot x_i$ 相距不到 $v_j$，故 $|a\cdot(x_i-z)|<v_j+2M\le V_j$。

1：设有三个独立方向。每个给出 $\mathcal Q$ 与 $\mathcal Q'$ 各一点的投影差小于 $v_j$。固定 $x\in\mathcal Q$，$x'\in\mathcal Q'$，簇径至多 $du_j$，故 $|a\cdot(x-x')|\le v_j+4du_j$ 对三个独立的 $a$ 成立。$\mathcal D$ 中三个独立方向的逆矩阵行和至多 $3$，于是 $|x-x'|\le3(v_j+4du_j)\le V_j$，两簇在尺度 $V_j$ 相连，与 $\mathcal Q$ 稳定矛盾。论证不管各方向用的是哪一枚、由哪一侧选出，这就是「三个独立约束」的核对。

2：两个这样的方向给出 $|x_2-x_2'|,|x_3-x_3'|\le2(v_j+4du_j)$，又 $|x_1-x_1'|\le C_5wL\le C_5s_j\le V_j$，同样得 $|x-x'|\le V_j$。∎

**引理 11（切向秩）。** $\mathcal V$ 是顶点集，$\mathcal I,\mathcal X\subset\mathcal V$ 不交，每个 $i\in\mathcal I$ 对 $a\in\{e_2,e_3,e_2+e_3\}$ 各有伙伴 $\pi(i,a)\in(\mathcal V\setminus i)\cup\{*\}$，不在 $\mathcal X\cup\{*\}$ 中的伙伴互不相同。则 $\mathbb R^{2\mathcal V}$ 上的式子 $a\cdot(y_i-y_{\pi(i,a)})$（$y_*=0$）的秩至少 $\frac54|\mathcal I|$。

*证明。* 把 $\mathcal X\cup\{*\}$ 排在最前，其余均匀随机排列。每个 $i\in\mathcal I$ 从排在它前面的伙伴中取至多两个方向，任意两个方向独立。从最后一个顶点起逐个检查，所取式子线性独立。设 $i$ 有 $k$ 个方向的伙伴在前部。$k\ge2$ 时恰取两个；$k=1$ 时平均取 $\frac13(1+2+2)$；$k=0$ 时四个对象中 $i$ 的名次均匀，平均取 $\frac14(0+1+2+2)=\frac54$。∎

原页用四个方向得 $\frac75$。三个方向已够，因为只需大于一。两个坐标方向恰得一，不够。

**引理 12（一层）。** 在第 $j$ 层末，$L_j:=\#\{i:r_i\ne j\}\le c_j+g_j+b_j+2\delta_j$，且
$$
 2\rho(L_j-2\delta_j)\le(1-2\kappa)r_*(V_j);\qquad\text{若 }s_j\ge wL:\quad2\rho(L_j-2\delta_j)+\tfrac d8-3t_0\le(1-2\kappa)r_*(V_j).
$$

*证明。* 大小 $m$ 的簇至多贡献 $m$，若其中有一枚更新则至多 $m-1$。没有更新的簇，或大小至少四，或计入 $b_j$，或大小至多三而不稳定。最后一种至多 $2\delta_j$ 个，因为尺度 $V_j$ 的一个分量若由 $k\ge2$ 个簇合成，则 $k\le2(k-1)$。$\sum(m-1)=c_j$，得第一式。另有 $g_j\le c_j/3$，$4g_j+b_j\le d$，$c_j+b_j\le d$。

*第二式。* 簇内长度至多 $u_j$ 的边给出 $3c_j$ 个独立的坐标差，都在 $V_j$ 以内。在公共核上每簇只剩一个三维变量，由引理 10 和 (RP) 另得 $(2+\epsilon_0)b_j$。故只需
$$2\rho\bigl(\tfrac43c_j+b_j\bigr)\le(1-2\kappa)\bigl(3c_j+(2+\epsilon_0)b_j\bigr),$$
取 $\kappa\le\epsilon_0/16$、$\kappa\le10^{-2}$、$\eta_1\le\epsilon_0/4$ 且 $\eta_1\le10^{-2}$ 即可。

*第三式。* $V_j\ge Ms_j\ge C_5wL$，所以 $x_{i,1}-\alpha$（$i\notin T$）全部可用，秩 $d-t_0$。簇内切向差给 $2c_j$，与前者独立。在公共核上，对 $b_j$ 中不含例外标签的至少 $b_j-t_0$ 个簇用引理 11，$\mathcal X$ 取含例外标签的簇，条件由引理 10.2 保证。于是
$$r_*(V_j)\ge d-t_0+2c_j+\tfrac54(b_j-t_0).$$
又 $2g_j+\frac34b_j\le\frac34(4g_j+b_j)\le\frac34d$，故左边至多 $2c_j+\frac54b_j+\frac78d-3t_0+\frac83\eta_1d$。与右边相差至少 $\bigl(\frac18-\frac83\eta_1-6\kappa\bigr)d+\frac34t_0\ge0$。∎

**引理 13（逐层计费，(LC)）。** 设 $c\le d$，$3c\le r\le3d$，两者不减，$s_J\le L\le Ms_{J+1}$。若实数 $\ell_j,\theta_j$（$1\le j\le J$）满足 $2\rho(\ell_j-2\delta_j)+\theta_j\le(1-2\kappa)r(V_j)$，则对 $\varepsilon\le\varepsilon_1(\kappa)$，
$$
 \log M\sum_{j\le J}(2\rho\ell_j+\theta_j)+2\varepsilon\int_1^Lc(y)\frac{dy}y\le(1-\kappa)\int_1^Lr(y)\frac{dy}y+Cd\log M .
$$

*证明。* 令 $V(y)=M^{11}y(L/y)^\varepsilon$，$dV/V=(1-\varepsilon)dy/y$，$V(s_{J+1})\le M^{12}L$。在 $[s_j,s_{j+1}]$ 上 $r(V_j)\le r(V(y))$，$\delta_j\le c(V(y))-c(y/M^2)$。积分并换元，
$$
 \log M\sum r(V_j)\le\frac1{1-\varepsilon}\int_1^Lr\frac{dy}y+Cd\log M,\qquad
 \log M\sum\delta_j\le\frac\varepsilon{1-\varepsilon}\int_1^Lc\frac{dy}y+Cd\log M .
$$
第二式中 $\int c(y/M^2)\,dy/y$ 覆盖 $[1,s_{J+1}/M^2]$，与 $[1,L]$ 只差对数长度 $3\log M$。用 $c\le r/3$，$r$ 的总系数至多 $\frac{1-2\kappa}{1-\varepsilon}+\frac{4\rho\varepsilon}{3(1-\varepsilon)}+\frac{2\varepsilon}3\le1-\kappa$。∎

*定理 B 的证明。* 在节点 $(t,\mathfrak s)$，$\sum_i(t-r_i)\le\sum_{j\le t}L_j$：每层末未更新的标签使该和加一，更新的标签清零。由引理 5，
$$
 \sum_je_j\log(L/s_j)=\int_1^L\#\{\text{边}:s_{\text{层}}\le y\}\frac{dy}y\le\int_1^Lc(y)\frac{dy}y .
$$
节点中第 $t+1$ 层的边同样满足引理 5。取 $\ell_j=L_j$（$j\le t$）、$\ell_j=0$（$t<j\le J$），$\theta_j=\frac d8-3t_0$（$s_j\ge wL$）、否则为零。$j\le t$ 用引理 12；$j>t$ 时条件只是 $\theta_j\le(1-2\kappa)r_*(V_j)$，由 $r_*(V_j)\ge d-t_0$ 得到。$s_j\ge wL$ 的层数 $m_w$ 满足 $\bigl|m_w\log M-\log\frac1w\bigr|\le3\log M$。代入引理 13，$\log M=20\log n$。∎

**推论 C（逐点上界）。** 在定理 B 的条件下，对 $d$ 枚标签的任意一批初始累积量，
$$
 \Bigl|\prod_{C\in\mathcal D_0}\operatorname{cum}(q_{x_i}:i\in C)\Bigr|^2\le n^{Cd}\beta^{2d}\,w^{d/8-3t_0}\,\mathrm e^{(1-\kappa)\mathcal R_*(x)} .
$$
*证明。* 定理 A 平方，$(L/s_J)^{2\rho d}\le(n^2M)^{3d}$，再用定理 B。∎

量词次序：$\epsilon_0\to\kappa\to\varepsilon\to\eta_1\to C\to(C_0,b_1)\to n_0$。$\eta$ 任意小都不改变 $\kappa,\varepsilon$。

## 六、推论

$R$ 为纪录，$\rho=1+\eta$，$\eta\le\eta_1$，$e=3-2\rho\ge0.98$，$Y=R^3b_R^2$，$K_r(\mathbf x)=\operatorname{cum}(q_{x_1},\dots,q_{x_r})$，未归一。$S$ 在边长 $O(R)$ 的盒内，第一坐标厚度 $vR$，$1/R\le v\le1$。常数可依赖模型、$C_0$ 和 $\eta$。对次数 $r$ 取 $n=\max(r,n_0)$，$n^{Cr}\le(C'r)^{Cr}$。

**推论 1（一个直径档，`degreebound` (3)、`bulk` (3)）。** $r\ge2$，$1\le L\le R$，$c_1>0$ 固定，$Q$ 为边长 $C_5L$ 的盒，$w=\min(1,vR/L)$。则
$$
 \sum_{\mathbf x\in(Q\cap S)^r,\ \operatorname{diam}\ge c_1L}|K_r(\mathbf x)|^2\le(Cr)^{Cr}\bigl(L^3B(L)^2\bigr)^rw^{r/8}.
$$
若只有 $r-t$ 枚限在 $S$，右边乘 $w^{-3t}$。若再要求某两枚的第一坐标相差至多 $b\ge1$，右边乘 $(b/L)^{\kappa/2}$。

*证明。* 推论 C，$\beta=b_R(R/L)^\rho$，$g=c_1L$，$d=r$，再用 (PS)，$|\mathcal L|\le Cr^2$。最后一条：$y\ge b$ 时 $r_*\ge1$，故 $\mathcal R_*\ge\log(L/b)$，用 $\mathrm e^{(1-\kappa)\mathcal R_*}\le(b/L)^{\kappa/2}\mathrm e^{(1-\kappa/2)\mathcal R_*}$。$L\le n$ 时直径条件不需要：取 $J=0$，$W_*=1$，$w\ge1/L$。∎

**推论 2（`cumulant_box`）。** $r\ge4$，$I$ 是相对宽度 $w(I)\ge1/R$ 的第一坐标区间，则
$$
 \sum_{\mathbf x\in S^r}|K_r|^2\le(Cr)^{Cr}Y^rv^{r/8},\qquad\sum_{\mathbf x\in S^r,\ x_{1}\in I}|K_r|^2\le(Cr)^{Cr}Y^rv^{r/16}w(I)^{1/4}.
$$

*证明。* 按直径的二进档 $L=zR$ 分组，超过 $R$ 的部分并入 $L=R$。以第一枚所在的边长 $L$ 的盒分块，碰到 $S$ 的盒至多 $Cz^{-2}(1+v/z)$ 个。由推论 1，除去 $(Cr)^{Cr}Y^r$ 后该档至多 $z^{er-2}(1+v/z)w^{r/8}$，$w=\min(1,v/z)$。$z\le v$：$\sum2vz^{er-3}\le Cv^{er-2}\le Cv^{r/8}$，用 $er\ge3.9$。$z>v$：$v^{r/8}z^{(e-1/8)r-2}$，指数为正，可和。

第二式：把整表沿 $e_1$ 平移 $0,\dots,\lfloor vR\rfloor$。$K_r$ 平移不变，移后都在厚度 $2vR+1$ 的层内，而固定移后的表只有至多 $w(I)R+1$ 个移量使第一枚来自 $I$。故和至多 $\min(1,Cw(I)/v)$ 乘第一式。再用 $\min(1,w/v)\le(w/v)^{1/4}$ 和 $\frac r8-\frac14\ge\frac r{16}$。∎

**推论 3（三阶逐点界）。** 对 $\varepsilon'>0$ 有 $C$，使边长 $O(R)$ 的盒内
$$
 |K_2(x,y)|\le CB(|x-y|\vee1)^2,\qquad|K_3(\mathbf x)|\le C\,b_R^3\,(R/D)^{2\rho}(R/\delta)^{\rho+\varepsilon'},
$$
$D$ 为直径，$\delta$ 为最短距离，都下截到一、上截到 $R$。

*证明。* $K_2$ 即 (P4)。$K_3$：定理 A，$L=R$，$d=3$，$\varepsilon=c\varepsilon'$，$n=n_0(\varepsilon)$ 固定，$J$ 为 $s_J\le D$ 的最大者。最近对 $\{i,k\}$ 距离 $\delta$，第三枚 $m$ 到两者至少 $D/2$。任一平面至多含 $\mathcal D$ 中四个方向，所以两个各张成至多二维的伙伴挡不住九个方向。

1. $V_j<\delta$：三枚各成稳定单点簇，都活跃（引理 9），伙伴至多两枚，都更新，$L_j=0$。
2. $u_j\ge\delta$，$V_j<D/2$：$\{i,k\}$ 和 $\{m\}$ 是稳定簇。$m$ 更新。$\{i,k\}$ 中活跃的一枚，同块内至多还有 $m$，也更新。$L_j\le1$。
3. 其余 $L_j\le3$。这些层的尺度满足 $u_j<\delta\le V_j$ 或 $V_j\ge D/2$，对数长度合计至多 $C\varepsilon\log(R/\delta)+C\log M$。

边至多两条，$s_j\ge\delta$（$\delta\le1$ 时平凡），附加费用至多 $(R/\delta)^{2\varepsilon}$。所以 $\mathcal W\le C(D/\delta)^\rho(R/\delta)^{C\varepsilon}$，乘 $(R/s_J)^{3\rho}\le C(R/D)^{3\rho}$ 即得。∎

**推论 4（低阶核，`low_schatten`、`far_kernel`、`bulk` (2)、(4)、(5)）。** $A_{b,z}$ 为 $|K_b|$ 限在 $S$ 和直径 $\asymp zR$ 的部分，$w=\min(1,v/z)$，$\varepsilon'$ 任意小。按任一单槽对余槽展开，除去 $Y^{b/2}$，
$$
 \|A_{2,z}\|_{\rm op}\le Cz^ew,\quad\|A_{3,z}\|_{\rm op}\le Cz^{3e/2}w^{1+e/2}(zw)^{-\varepsilon'},\quad\|A_{b,z}\|_2\le Cz^{-1}(1+v/z)^{1/2}\,\langle\text{同一上界}\rangle .
$$
从而
$$
\begin{aligned}
 \||K_2|\|_{\rm op}&\le CY v^{e-\varepsilon'},&\||K_3|\|_{\rm op}&\le CY^{3/2}v^{3e/2-\varepsilon'},\\
 \||K_2|\|_4&\le CYv^{e-1/2-\varepsilon'},&\||K_3|\|_4&\le CY^{3/2}v^{3e/2-1/2-\varepsilon'},
\end{aligned}
$$
且 $\||K_b|_I\|_4\le CY^{b/2}v^{0.1}w(I)^{1/4}$。$v=1$ 时即 $\|A_{b,z}\|_{\rm op}\le Cz^{eb/2-\varepsilon'}$，$\|A_{b,z}\|_2\le Cz^{eb/2-3/2-\varepsilon'}$。

*证明。* 两组指标各按第一枚所在的边长 $zR$ 的盒分块，每块行、块列只碰到有界个非零块，故算子范数至多为最大块的 $\ell^2$ 范数的常数倍，总 $\ell^2$ 范数再乘块数的平方根。块内平方和，$D=zR$：$b=2$ 时位置数 $(CD^3w)^2$，乘 $b_R^4z^{-4\rho}$，得 $Y^2z^{2e}w^2$。$b=3$ 时最近对的第二枚在距离 $\delta$ 的壳内至多 $C\delta^2\min(\delta,vR)$ 个，$\sum_\delta\delta^2\min(\delta,vR)(R/\delta)^{2\rho+2\varepsilon'}$ 在 $\delta=\min(D,vR)=Dw$ 处最大，两侧都是几何级数，得 $Y^3z^{2e}w^2(zw)^{e-2\varepsilon'}$。

对 $z$ 求和：$z\le v$ 时算子范数为正幂；$z>v$ 时分别为 $vz^{e-1}$ 和 $v^{1+e/2}z^{e-1}$，至多多付 $\log(2/v)$。四阶范数用 $\|A\|_4\le(\|A\|_{\rm op}\|A\|_2)^{1/2}$：$z\le v$ 给 $v^{1/4}z^{eb/2-3/4}$，指数为正；$z>v$ 给 $z^{e-3/2}$ 的几何级数，都在 $z=v$ 处取到。区间 $I$：$\|\cdot\|_4^4$ 是非负项的四次迹，平移不变，同推论 2 的平移得因子 $\min(1,Cw(I)/v)^{1/4}$。带号的核由迹的绝对值控制。∎

`bulk` (2) 第二行由 $\|AB\|_2\le\|A\|_4\|B\|_4$ 直接得到。$r\ge4$ 的 $\|K_r\|_{\rm op}\le\|K_r\|_2$ 见推论 2。

**推论 5（例外槽，`fold` (5)、(6)）。** $N=R/W$，$r$ 枚中有 $t$ 枚只限在边长 $O(R)$ 的盒内，其余限在厚度 $CW$ 的层。则
$$
 \|K_{r;t}\|_2\le(Cr)^{Cr}Y^{r/2}N^{-r/16+3t/2}\ (r\ge4),\qquad\|K_{b;0}\|_{\rm op}\le CY^{b/2}N^{-be/2+\varepsilon'}\ (b=2,3),
$$
$t>0$ 时 $\|K_{b;t}\|_{\rm op}\le CY^{b/2}$。

*证明。* $t<r$ 时以一枚普通槽定盒，盒数同推论 2。推论 1 的附加因子 $w^{-3t}\le N^{3t}$，其余求和不变。$t=r$ 时用 $v=1$ 的推论 2。二、三阶即推论 4，$t>0$ 时取 $v=1$。∎

例外槽只在三处改变计数：少 $t$ 行法向约束；含例外槽的至多 $t$ 个簇不要求伙伴；伙伴落在这种簇时允许重复，因为这种簇排在最前（引理 11 中 $k\ge1$ 的情形）。

**推论 6（一枚不动的插入）。** $\mathbb EZ=0$，$\|Z\|_2\le1$，$\operatorname{supp}Z$ 在某点 $z$ 的半径 $\max(r,n_0)^{20}$ 盒内，$z$ 任意。对 $r\ge1$，
$$
 \sum_{\mathbf x\in S^r}|\operatorname{cum}(Z,q_{x_1},\dots,q_{x_r})|^2\le(Cr)^{Cr}Y^rv^{r/8}.
$$
左边的累积量就是 $Z$ 与 Appell 读数之积的期望，即 $\mathbb E[Z\,\partial_{\zeta_{x_1}}\cdots\partial_{\zeta_{x_r}}(\mathrm e^{\zeta\cdot q}/\mathbb E\mathrm e^{\zeta\cdot q})]_{\zeta=0}$。

*证明。* 推论 C 取 $L=R$，一块 $\{*\}\cup[r]$。它含 $*$，不需要直径条件，所以 $r\ge1$ 即可，也不必分直径档。∎

**半空间上的 $Z$ 不适用。** 设 $Z$ 依赖 $x_1\le0$ 的全部自旋。除 $e_1$ 外的八个方向都被 $Z$ 挡住，且不给出约束。取 $r=2$，$x_1,x_2$ 第一坐标相同、切向相距 $\asymp L$，则 $e_1$ 也被对方挡住，两枚从不更新，$W_*\asymp L^{2\rho}$。第一坐标差约 $\delta$ 的表占 $\delta/L$，平方费用为 $(L/\delta)^{4\rho}$，求和发散。这不是陈述本身的反例，而是说明模块六的单侧界必须先作镜像和切向横移（`P/orthogonal.md` (4)），再用两侧版本。定理 A 对关系 $\sim$ 取「同侧」时直接可用，计数须另加 $x$ 方向的间隔。

## 七、原页缺漏与处理

| 原页 | 问题 | 处理 |
| --- | --- | --- |
| 容量重置只有描述 | 常数是否逐层累乘不清楚 | 势函数 (V5)，每条边一次 $\Theta$ |
| 卷积常数「每串一次」 | 要跨层记录串的起点 | 保留原始 $F_i$，引理 8 的四项恒等式，永不卷积 |
| 支撑半径「沿路径相加」 | 需要路径 | 带质量 $m_i$ 的归纳量 $(3m_i-2)s_j$ |
| 分支数 $C^{r-1}(r!)^3$ | 与误差项的层数混在一起 | $\phi=\prod(|C|-1)!$，每步不增 |
| 边「无环」 | 拆分后同一边分量可含几枚活跃代表 | 引理 5 的等式，不用图论 |
| 空带误差 (5) | 对两侧的一般联合函数不成立 | (P5) 写成单侧读数之积 |
| 三个独立约束只写「同一核对」 | 伙伴可用簇中不同标签、可互选 | 引理 10.1，对两簇各取一固定点 |
| `bulk` (3) 提前结束的分支 | 以后各层仍要付 $\theta_j$ | $\ell_j=0$，$\theta_j\le(1-2\kappa)r_*$ 自动成立 |
| 层的上限 $v_j\le g/M^{10}$ | 对 $h=0$ 多余 | 只需 $s_J\le g$ |
| 低阶核引 `power` (3) 和生成树 | 另需解析差分 | 推论 3，由定理 A |

对接口的更正：

* `except_kernel` 的 $\ell^2$ 界须加 $r\ge4$。$r=2$ 时 $Y^{-2}\sum_x|K_2(x,x)|^2\asymp R^{-3}b_R^{-4}$，在 $b_R\asymp R^{-1}$ 时为 $R$。
* `far_kernel` 的 $\ell^2$ 界只对直径 $\asymp zR$ 的一档成立，不能写成「直径至多 $zR$」，理由相同。
* `layer_charge` 须带 $\theta_j$，`rank_pair` 须允许固定的外部伙伴 $*$。

## 八、清单

| 引理 | Lean 行数 | 依赖 |
| --- | --- | --- |
| 读数、包络、截断、乘积 | 200–350 | (P2) |
| 1 平均的矩 | 200–350 | (P3)、(P4) |
| 2 尾部 | 80–140 | |
| 3 累积量界与合并恒等式 | 250–400 | `partition_tensor` |
| 4 无界读数的分离 | 180–300 | (P5)、2 |
| 状态、近对步、可达关系 | 200–350 | |
| 5 登记边 | 120–200 | |
| 6 分支数 | 80–140 | |
| 7 近对步 | 250–400 | 2、3 |
| 8 更新步 | 180–300 | 1、3、4、(P6) |
| 定理 A | 250–400 | 5–8 |
| 9、10 跨越与伙伴 | 220–380 | |
| 11 切向秩 | 120–200 | |
| 12 一层 | 200–350 | 9–11、(RP) |
| 13 计费 | 200–350 | 归入模块四 |
| 定理 B、推论 C | 150–250 | 5、12、13 |
| 推论 1、2 | 300–500 | (PS) |
| 推论 3 | 200–350 | 9、10 |
| 推论 4 | 300–500 | 推论 3 |
| 推论 5、6 | 150–280 | |

合计约 3600–6100 行，不含 `start` 和模块四。可以先写 2、3、5、6、9–11，它们不依赖模型。

## 九、存疑

1. **(P5)** 是最重的输入：六个面对角方向都要整层 Markov 性、正转移和 $|p|\le CE$，本页全部引用。
2. **(RP)** 只引用，没有重证。对 $4^3$ 格点的子集随机搜索，秩与顶点数之比最小为 $2.5$（立方体的八个顶点），未见反例，但这不是证明。
3. 引理 5、9、12 以 $\rho=1$、$M=10$、$\varepsilon=10^{-2}$ 对 $d\le6$ 的随机分层位置、单一初始块逐分支核对，约三万个层末状态，含薄层而不含例外标签和 $*$，全部成立。引理 6 的递推（$m\le14$）、引理 3.2 的恒等式（$m\le6$，随机有限律）和引理 10 的常数 $3$ 用精确算术核对。
4. 推论的常数依赖 $\eta$（$z>v$ 处的级数）和 $b_1$，与 $R$ 无关。若要求对 $\eta\to0$ 一致，把相应的和换成 $\log(2/v)$，已包含在 $v^{-\varepsilon'}$ 中。
5. 带保留标记的情形（$h>0$）没有写。装饰状态可照搬，但 (P5) 须允许同一方向上多枚同时消矩。

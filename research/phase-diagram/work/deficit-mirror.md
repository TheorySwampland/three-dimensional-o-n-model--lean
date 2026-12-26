# 镜像矩

[快纪录的四阶亏损](deficit.md)模块七的论证。形式化采用下文的[Lean 路线](#lean-路线)。来源 `slow/exchange.md` (2)、`slow/doublet.md`，频带版见 `slow/subspace.md`。逐层合并用[一般形式](deficit-merge.md)，见「输入」。行数为阅读估计。

**Lean 已证。** [`Deficit.mirror_moment`](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/Decay/Deficit/Mirror/Result.lean)（`87e84d2a`）由 `Setting β ν i j` 得到 `MirrorMoment i j ν`。`mirror_moment'` 给出消矩阶数提高后的统一版本。`Mirror.Total.of_weak` 合并三部分，分别为孤立点较少时的 `Weak.estimate`、孤立点较多时的 `Strong.sparse` 和不超过两枚标签时的 `Short.control`。下文记录原手稿的参数选择，实际量词以 `Interface/Mirror.lean` 为准。

## 结论

**定理 `mirror_moment`。** 存在绝对常数 $\kappa'>0$、$C$，对每个 $0<\epsilon\le1$ 存在 $C_\epsilon$ 与 $N_0(\epsilon)$，使在下文的设置中，当 $N=R/W\ge N_0(\epsilon)$、$\eta\le\eta_1$、$l=f+b\le N^{\kappa'}$ 时
$$
 \bigl|\mathbb E[(F\cdot\Theta F)\,R_*^b]\bigr|\le C_\epsilon^{\,l}\,l^{l/2}\,N^{C((\epsilon+\eta)l+t)},
$$
$l=0$ 时右端取一。$F$ 的普通槽可用任意「容许行核」（定义 2），因此频带版 $P_{d/2}-P_d$ 也包含在内。

* $N_0(\epsilon)$ 是新加的：证明要用 $M=N^\delta\ge l^{1000}$。下游只用 $N\asymp j^{A-2}\to\infty$，够用。
* $\epsilon>\sigma$ 时由粗界直接得到（L7），因此量词可取「对所有 $\epsilon$」。

## 参数次序

$$
 \lambda=\tfrac1{100}\to\theta=10^{-6}\to\delta\to\sigma\le\delta/500\to\kappa'\ll\delta\to\epsilon\to k=\lceil2000/\epsilon\rceil,\ K_0=10^6\to C_\epsilon,N_0 .
$$
$\delta,\sigma,\kappa'$ 都是绝对常数。$M=\lceil N^\delta\rceil$。$K=\lceil C_\delta m\rceil$ 是平滑阶数，$m$ 为分量中的标签数。

## 设置

模型分量数记为 $\mathfrak n\in\{3,4\}$，以免和 $N$ 混淆。$\mu$ 为零场态，$Q=q/\sqrt Y$，$Y=R^3b_R^2$，$B(s)=b_R(R/s)^\rho$，$\rho=1+\eta$。$\Theta$ 是关于 $x=0$ 的反射，$\mathcal P$ 为 $x\le0$ 的全部自旋。$g=\max(1,WN^{-\sigma})$。

**定义 1（层与格胞）。** 层 $L_w=\{w\le x<2w\}$，$w$ 二进，$g\le w\le W$，$n_w=R/w$。格胞边长 $d_w\asymp\max(1,wn_w^{-\epsilon})$。$P_w$ 是在每个完整格胞的每个奇偶类上，到逐坐标次数 $<k$ 的多项式的正交投影；$d_w\le100k$ 时取恒等。核界 $|P_w(p,q)|\le C_kd_w^{-3}$，且只在同一格胞内非零。$U=\bigoplus_wP_wQ$。

**定义 2（容许行核）。** 层 $w$ 上的线性映射 $H$ 称为边长 $d$ 的容许行核，若：

* (i) $H(x,y)\ne0$ 只在 $x,y$ 属同一个边长 $d$ 的完整格胞、同一奇偶类时成立，其中 $d\le d_w$；
* (ii) $H=a\,\mathrm{Id}+K$，$a\in\{0,1\}$，$|K(x,y)|\le C_Hd^{-3}$；
* (iii) 对该格胞上逐坐标次数 $<k$ 的多项式 $p$，有 $Hp=0$。

例外槽的行核只要求 (i)(ii)，$d\le CW$，支撑在 $x\ge g/2$。

**定义 3（表与交叠）。** $F=(\bigotimes_iH_i)\mathcal A^\mu_f$，其中 $\mathcal A^\mu_f$ 是 $Q$ 的零场 Appell 张量，$t$ 个槽是例外槽。平移权 $a_w$ 支在 $\mathcal D_w=8w\{-K_0,\dots,K_0\}$ 上，对称，$a_w(0)=1$，且对次数 $<K_0$ 的多项式消矩。存在性：偶次矩方程是关于 $j^2$ 的 Vandermonde 方程组，系数只依赖 $K_0$。
$$
 R_w=\sum_{p,q}P_w(p,q)\sum_{u}a_w(u)\,Q_{p+ue_1}Q_{\Theta q+ue_1},\qquad R_*=\sum_wR_w .
$$

## 输入

* **I1（谱锥）。** 模块一 `lattice_cone`：对 $e_1,e_2,e_3,e_1+e_2$ 等方向的转移 $P=e^{-E}$ 及与它正交的平移 $U_v=e^{\mathrm ip\cdot v}$，在联合谱上 $|p\cdot v|\le C|v|E$。
* **I2（分离消矩）。** `P/branching.md` (5)，即模块一 `separated`。须陈述成允许 $\|F_i\|_p\le(Cp)^2H_i$ 的形式，因为 L9 的乘积插入只有 $p^2$ 增长。证明只把幅度分层的尾从 $e^{-c2^l}$ 换成 $e^{-c2^{l/2}}$。
* **I3（秩）。** 模块四：`rank_pair`（`P/rankgraph.md` (1)），`position_sum`（(2)），逐层计费（(3)）。
* **I4（细格固定阶）。** 模块六：`fine_single`，`fine_low`（$j\le2$）。
* **I5（逐层合并）。** [deficit-merge.md](deficit-merge.md) 的一般形式，用两次。层 $s_j=M^j$，$u_j=s_j/M$，$v_j=M^{10}s_j(L/s_j)^\theta$。
  * **第一段**，尺度至 $W$：$\sim$ 为「在镜面同侧」。$\operatorname{free}_j(C,i)$ 只与同侧、同块的标签比较：有一个 $a\in\mathcal D$ 使投影差都 $\ge v_j$。(G2) 由 L5、L6 给出，$\mathsf g_j=(Cs_j/v_j)^{K/2}+(Cv_j/g)^{K/2}$。$H$ 是保留标签，$\mathcal U$ 是粗标签的平移和细标签的插值节点。
  * **第二段**，$L=R$：$\sim$ 取全部对，$\operatorname{free}$ 只用 $\mathcal D'=\{e_2,e_3,e_2\pm e_3\}$，只取 $s_l\ge WN^{2\lambda}$ 的层，$H=\varnothing$。初态是第一段的末态。许多孤立点的情形（L10）不需要第二段。
* **I6（历史的性质）。** 对可达关系归纳，L8 只用这三条：
  * (H1) 第 $j$ 层登记的边长 $\le s_j$，所有登记边构成森林（即 deficit-merge 引理 5）；
  * (H2) 若 $S$ 没有登记边连向外部，且某个初始块同时碰到 $S$ 与外部，则 $S$ 内仍有活跃代表（引理 9）；
  * (H3) 第 $j$ 层近对处理完后，同一块中相关的两枚相距 $>s_j$；未更新的代表在每个可用方向上都有相关的同块代表，投影差 $<v_j$（引理 10 的第一步）。

## 引理

### L1 行核类（200–300 行）

**陈述。** 设 $H$ 是边长 $d$ 的容许行核，$P_d$ 是同一格胞上的投影。则：

1. $HP_d=0$，从而 $H=H(1-P_d)$；
2. $\|H\|_{\rm op}\le1+C_kC_H$；
3. $H^{\mathsf T}H$ 仍是容许行核，常数变为 $C'$；
4. 若 $\mathcal I$ 是格胞上固定节点的张量积插值，则 $H=H(1-\mathcal I)$；
5. 频带 $P_{d/2}-P_d$ 与 $1-P_{d_{\min}}$ 都是边长 $d$ 的容许行核，$C_H=8C_k$。

**证明。**

* 1 由 (iii) 直接得到。
* 2 用 Schur 检验：行和与列和都 $\le1+C_k$。
* 3：$H^{\mathsf T}H(y,y')=\sum_xH(x,y)H(x,y')$，支撑仍在同一格胞内，界为 $a^2\delta+O(d^{-3})$。消矩：$H^{\mathsf T}(Hp)=0$。
* 4：$\mathcal I$ 的像是多项式，故 $H\mathcal I=0$。
* 5：多项式限制到子格胞仍是同类多项式，于是 $P_{d/2}p=P_dp=p$。

### L2 标签展开（200 行）

**陈述。**

1. $F\cdot\Theta F=\sum_{\mathbf y,\mathbf y'}\prod_i(H_i^{\mathsf T}H_i)(y_i,y_i')\cdot\mathcal W_{\mathbf y}\,\Theta\mathcal W_{\mathbf y'}$，其中 $\mathcal W_{\mathbf y}$ 是 $Q_{\mathbf y}$ 的零场 Wick 积。
2. $R_*=U\cdot\Theta U+J+\Theta J$，其中 $J$ 只用 $x>0$ 的坐标。
3. $\mathbb ER_w=0$。

**证明。**

* 1：张量缩并，再用 L1.3 与 Appell 张量的多线性。
* 2：$u=0$ 的项用 $P_w^2=P_w=P_w^{\mathsf T}$。$u\ge8w$ 时两端的第一坐标为 $x_p+u>0$ 和 $u-x_q\ge6w$。$u<0$ 的项就是 $\Theta J$：换名 $p\leftrightarrow q$，并用 $a_w$ 的对称性。
* 3：$\mathbb E[Q_{p+u}Q_{\Theta q+u}]$ 与 $u$ 无关，而 $\sum_ua_w(u)=0$。

**标签。** 细标签是一个槽 $i$，配上核 $H_i^{\mathsf T}H_i$ 及其两端 $y_i$（前方）和 $\Theta y_i'$（后方）。粗标签是一个 $R_w$ 因子，配上 $(p,q,u)$ 及两端 $p+ue_1$、$\Theta q+ue_1$；两端在哪一侧只由 $u$ 决定。每个端点都满足 $|x|\ge g$。粗标签两端的法向距离 $\ge2w$。

### L3 跨面分拆与连通分解（350–450 行）

**陈述。** 记 $A$ 为前方细端点集，$B$ 为后方细端点集，$C$ 为全部粗端点。

1. 对固定位置，
$$
 \mathbb E[\mathcal W_A\,\mathcal W_B\,X_C]=\sum_{\pi}\prod_{\beta\in\pi}\kappa(X_\beta),
$$
求和取遍所有满足「无块 $\subseteq A$，无块 $\subseteq B$」的分拆 $\pi$。
2. 令标签图把同一块碰到的标签相连，记 $C(D)$ 为分量 $D$ 内全部连通项（位置、权、分拆）之和。则
$$
 \mathbb E[(F\cdot\Theta F)\textstyle\prod_cR_{w_c}]=\sum_{\Pi\text{ 为标签分拆}}\ \prod_{D\in\Pi}C(D).
$$
这是恒等式，与符号无关。

**证明。**

1. Wick 积的对角公式：$\mathcal W_A$ 的生成函数是 $e^{z\cdot X_A-\log\mathbb Ee^{z\cdot X_A}}$，取对数后，完全落在 $A$ 内的累积量被消去。
2. 块条件逐块成立，每个标签的位置与权独立求和，所以按分量分组后可以分离。

单块 $\{x\}$ 为零（$Q$ 已中心化），且被块条件排除。

### L4 分量计数（250 行，已手核）

**陈述。** 设分量界为
$$
 |C(D)|\le C_\epsilon^m N^{C((\epsilon+\eta)m+t_D)}\ (m\le2),\qquad |C(D)|\le(C_\epsilon m)^{Cm}N^{-cm+Ct_D}\ (m\ge3).
$$
则当 $(C+2)\kappa'<c/2$、$N\ge N_0(\epsilon)$ 时定理成立。

**证明。** 先固定各粗标签的深度，层数 $O(\log N)$，代价 $(C\log2N)^b\le C_\epsilon^bN^{\epsilon b}$。设有 $r$ 枚标签落在大小 $\ge3$ 的分量中：

* 选出这 $r$ 枚：$\binom lr$ 种；
* 把它们分成分量：至多 $r^r$ 种；
* 其余 $l-r$ 枚分成单枚与两枚：电话数 $T(l-r)\le C^ll^{(l-r)/2}$ 种；
* 大分量的 $\prod_k(C_\epsilon m_k)^{Cm_k}\le(C_\epsilon r)^{Cr}$。

合计至多
$$
 C_\epsilon^lN^{C((\epsilon+\eta)l+t)}\,l^{l/2}\sum_r\binom lr\bigl(C_\epsilon l^{C+1}N^{-c}\bigr)^r\le(2C_\epsilon)^l\,l^{l/2}N^{C((\epsilon+\eta)l+t)},
$$
因为 $l^{C+1}\le N^{c/2}$，且 $N\ge N_0$ 时 $C_\epsilon N^{-c/2}\le1$。

### L5 平移再生（350–450 行）

**陈述。** 设第一段的一份项是若干普通矩之积 $\prod_\beta\mathbb E[A_\beta B_\beta]$，$A_\beta$ 支在 $x\ge c_1g$，$B_\beta$ 支在 $x\le-c_1g$，支撑半径 $\le Cms\ll g$。令
$$
 f(t)=\prod_\beta\mathbb E[A_\beta\,\tau_{tw}B_\beta],\qquad w=e_2+2e_3 .
$$
取 $b=\sqrt{gv}$，$K$ 个整数节点 $t_a\in[b/2,b]$，两两间隔 $\ge cb/K$；$c_a$ 是在零点重现次数 $<K$ 的多项式的 Lagrange 权。则
$$
 \sum_a|c_a|\le(2\mathrm e/c)^K,\qquad
 \Bigl|f(0)-\sum_ac_af(t_a)\Bigr|\le(Cv/g)^{K/2}\prod_\beta\|A_\beta\|_2\|B_\beta\|_2 .
$$
此外节点可以选成：对每个 $a$，指定的前方代表沿其指定方向（$\ne e_1$）与所有平移后的后方代表的投影差都 $\ge v$。

**证明。**

* **谱表示。** 由反射正性与整面 Markov 性，$\mathbb E[A\tau_{tw}B]=\int e^{-2c_1gE}e^{\mathrm itp\cdot w}d\nu$，全变差 $\le\|A\|_2\|B\|_2$。乘积在张量积空间上表示，能量相加，$|\sum_\beta p_\beta\cdot w|\le C\sum_\beta E_\beta$（I1）。
* **Taylor 余项。** $|R_K(t)|\le(Cb)^K\sup_EE^Ke^{-cgE}/K!\le(C'b/g)^K$，用到 $K^K/K!\le\mathrm e^K$。
* **Lagrange 权。** $|\ell_a(0)|\le(K/c)^{K-1}/((a-1)!(K-a)!)$，对 $a$ 求和得 $\le(2\mathrm e/c)^K$。
* **节点选取。** 对每个后方代表和 8 个非法向方向，坏的 $t$ 构成长度 $\le4v$ 的区间（$|a\cdot w|\ge1$），坏区间至多 $32m$ 个。把 $[b/2,b]$ 分成 $2K$ 段，每段长 $b/(4K)$，取奇数号的段。因为 $g/v\ge M^{10}\ge m^{10^4}$，每段的好集长度 $\ge b/(8K)\ge2(32m+1)$，含有整数点。

### L6 双侧独立合并（250–350 行）

**陈述。** 第一段的 (G2) 成立。代价 $W=W_+W_-$，其中 $W_\alpha\le V_\alpha$，$V_\alpha$ 是 $\alpha$ 侧「侧历史」代价的上确界，只依赖 $\alpha$ 侧的端点位置。

**证明。**

* 近对距离 $\le s_j\le v_j\le g/M^{10}<2g$，所以只能是同侧的近对。
* 更新误差：先对后方用 L5 再生，再在每个 $f(t_a)$ 上对该代表用 I2，得 $(Cs_j/v_j)^{K/2}$。合计 $(Cm)^{Cm}C^K[(Cv_j/g)^{K/2}+(Cs_j/v_j)^{K/2}]$。
* 由 $g\ge W/M$ 得 $(v_j/g)^{K/2}\le(s_j/W)^{0.2K}$。取 $K=C_\delta m$，可带出 $(s_j/W)^{A_0m}$。
* **侧历史。** 当前块的结构依赖于两侧的拆分，所以把 $V_\alpha$ 定义为所有满足 (H1)–(H3)（限于 $\alpha$ 侧）的序列的上确界。原页只写「本侧分支的上确界」，这里补全。

### L7 位置种类与粗界（250–350 行）

**陈述。**

1. 按切向 $W$ 格盒给每个标签编号，例外标签另加 $O(N)$ 种法向编号，共 $\le C^mN^{2m+t_D}$ 份。
2. 粗核放宽：$C_kd^{-3}\le C_\epsilon W^{-3}N^{3\sigma+3(1+\sigma)\epsilon}$。
3. $W^3B(W)^2/Y=N^{-1+2\eta}$。
4. 粗界：$|C(D)|\le(C_\epsilon m)^{Cm}N^{(1+2\eta+C(\sigma+\epsilon+\delta))m+Ct_D}$。

**证明。**

* 2：$d\ge wn_w^{-\epsilon}\ge WN^{-\sigma}N^{-(1+\sigma)\epsilon}$；$d=1$ 的情形另行验证。
* 4：L8 的 (8) 对所有编号直接求和。
* $\epsilon>\sigma$ 时，4 已含在 $N^{C'(\epsilon+\eta)m}$ 中（$C'=(1+2C)/\sigma$），定理直接成立。
* 含例外槽的一枚或两枚分量也用 4，因为 $t_D\ge1$。

### L8 双份计费（600–800 行）

**陈述。** 对固定编号和固定细行偏移，第一段（尺度 $\le W$）主项之和至多
$$
 (C_\epsilon m)^{Cm}M^{Cm}N^{C(\epsilon+\sigma)m}\,W^{3m}B(W)^{2m}. \tag{8}
$$

**证明。**

* **Cauchy。** $\int_{\rm f}\int_+\int_-V_+V_-\le\prod_\alpha\bigl(\int_{\rm f}(\int_\alpha V_\alpha)^2\bigr)^{1/2}$。平方中两份拷贝共用细位置（权 2），粗位置各自独立（权 1）。
* **位置电荷。** 对第 $i$ 层，$\rho L_i\le0.999\,r(Mv_i)+Ce_i$。逐簇核对，$a$ 为簇的几何位置数：
  * $a\ge4$：$3(a-1)\ge9a/4$。
  * $a=3$ 且含权 1 的位置：$6>5$。
  * $a=2$ 两个都权 1：$3>2$。
  * $a=2$（细 + 粗）：拷贝 2 只有细端点。含它的块必含簇外元素（单块为零），由 (H2)，它在拷贝 2 中活跃；若未更新，选入第一批。
  * $a\le3$ 全细：每份拷贝都有活跃代表；两份都有更新时载荷 $\le2(a-1)$，否则选入。
  * 单个粗端点：由 (H2) 活跃，未更新则选入。
  * 由此 $L_i\le2(c_i+g_i+b_i+2d_i)$。
  * 伙伴取自 (H3)，同侧同拷贝，在簇外（簇径 $<s_i$）。同一伙伴的三个独立方向会给出距离 $\le C(v_i+mu_i)<Mv_i$，与稳定性矛盾。互选时同理。
  * 由 I3 (1)，$r\ge3c_i+(2+\tfrac1{200})b_i$；再加 $g_i\le c_i/3$：$2\rho\cdot\tfrac43c\le0.999\cdot3c$，$2\rho b\le0.999\cdot2.005b$。
* **边费。** 每份拷贝的登记边构成森林，边费 $\le2\theta\int c\,dv/v\le\tfrac{2\theta}3\int r\,dv/v$。
* **求和。** 用 I3 (3)，然后 I3 (2)，再乘回 (5) 与 $B$ 因子。

### L9 保留有号和（500–700 行）

**陈述。** 被保留的标签在某一切向与其余标签相距 $\ge WN^\lambda/2$。第一段结束时：

* 每个保留细标签得 $(C_kd/w)^{k}\le C_kN^{-\epsilon k}$（两端合计）；
* 每个保留粗标签得 $C_{K_0}(CK_0N^{-\lambda})^{K_0/2}$；

(8) 的其余部分不变。

**证明。**

* **细标签。** 由 L1.4 改写：左侧 $H$ 行取绝对值展开（行和 $\le C_k$），保留右侧的 $1-\mathcal I$（$O_k(1)$ 个平移，半径 $Cd$，$k$ 阶消矩）。两端沿 $x+y$ 方向：与本标签对侧相距 $\ge2w-d$，与其余标签相距 $\ge WN^\lambda/2-CK_0W$。所以它们在小尺度总能单独更新，从不进入近对。其余代表只按对全部保留位置都适用的方向更新。末尾用 I2。
* **粗标签。** 固定 $p,q$，只保留 $u$ 的有号和。两端视为乘积图上的一枚插入（给每个矩一份独立副本），沿 $y$ 方向转移，$e_1$ 平移在转移切片内。由 I1 的乘积形式及 I2 的 $p^2$ 版本得到增益。
* **伙伴核对。** 若伙伴是保留端点，三个独立方向会与切向分离矛盾。因此可把保留端点当作外部常数行，L8 的结论不变。

### L10 许多孤立点（250 行）

**陈述。** 设 $m\ge3$。孤立指某一切向编号与所有其它标签相差 $>N^\lambda$，孤立数记为 $h$。若 $t_D\ge m/1000$ 或 $h\ge m/8$，则 $|C(D)|\le(C_\epsilon m)^{Cm}N^{-cm+Ct_D}$。

**证明。**

* $t_D\ge m/1000$：直接用 L7.4。
* 否则：取同一方向的孤立标签，至少 $h/2$ 枚。每个例外端点沿 $x+y$ 至多挡住一枚（孤立点的投影两两相距 $\ge WN^\lambda/2$），扣去 $2t_D$ 枚。再取同一类型，剩下至少 $m/64$ 枚，用 L9。增益 $\le N^{-31m}$，足以支付 $N^{2m+t_D}$ 份编号与 L7.4 的 $N^{(1+\dots)m}$。

### L11 二维计数（600–800 行）

**陈述。** 若 $m\ge3$、$h<m/8$、$t_D<m/1000$，则
$$
 |C(D)|\le(C_\epsilon m)^{Cm}M^{Cm}N^{[1+2\eta+C(\sigma+\epsilon)-1.2(1-2\lambda)]m+Ct_D}\le(C_\epsilon m)^{Cm}N^{-0.1m+Ct_D}.
$$

**证明。** 第二段用 I5，$L=R$，$\mathcal D'=\{e_2,e_3,e_2\pm e_3\}$，只取 $s_l\ge WN^{2\lambda}$ 的层。

* **每层计数** $r_2(Mv_l/W)+U_l\ge\tfrac54m-C(e_l+t_D)$。按簇分类，单位为每个标签：
  * $a\ge3$：$2(a-1)\ge4a/3$；
  * 稳定双点：$2$，再加更新或 $7/5$；
  * 未更新的单点：$7/5$。四个伙伴分属四个不同的簇；在随机次序下，前面的伙伴数均匀分布于 $\{0,\dots,4\}$，二维中任两个方向独立，平均 $(0+1+2+2+2)/5$；
  * 更新且非孤立的单点：$1+1$（$N^\lambda<Mv_l/W$）；
  * 孤立单点：$1$。

  合计 $\ge\tfrac43m-\tfrac h3\ge\tfrac54m$。活跃代表由 (H2) 及 $m\ge3$ 的连通性给出。
* **跨层求和。** $\mathcal R_2+\log M\sum U\ge\tfrac54(1-2\lambda)m\log N-Cm\log M$。
* **收口。** 每次更新带来 $M^{-\rho}$（每次更新把尺度至少放大 $M$），取 $\beta=0.96$，用二维的 I3 (2)。

### L12 小分量（400–500 行）

**陈述。** $m=1,2$ 且无例外槽时，$|C(D)|\le C_\epsilon N^{C(\epsilon+\eta)m}$。

**证明。** 按分量类型分情形：

* **单粗：** $C=\mathbb ER_w=0$（L2.3）。
* **单细：** $C=\mathbb E\|H\,\mathbb E[Q\mid\mathcal P]\|^2$，用 L1.1、L1.2 及 I4 `fine_single`。
* **两细：** $C=S(\{i,l\})-C(\{i\})C(\{l\})$，用 I4 `fine_low`。
* **深度可比**（同层两粗，或粗细深度比 $\le100K_0$）：重跑 L8 与 L11，$W\to w_0$，$\delta'\le\epsilon$，第二段只要求 $r_2+U\ge m-Ce$，取 $\beta=1-\epsilon$。
* **深度不同的两粗：** $|\mathbb ER_wR_v|\le(\mathbb ER_w^2\,\mathbb ER_v^2)^{1/2}$。
* **深度比 $>100K_0$ 的粗细：** 保留两端细差分，沿法向取得 $C_\epsilon N^{-\epsilon k}$。

### L13 主定理（150 行）

由 L3、L10–L12 得到 L4 的分量界，再由 L4 得到定理。$\epsilon>\sigma$ 的情形见 L7。

合计约 4600–6300 行。

## 高斯模型核对

取 $q=|\varphi|^2-\mathbb E|\varphi|^2$（无质量 GFF），则 $\rho=1$，$Y\asymp R$，累积量都是圈。粗标签近似为一个法向偶极（两端相距 $\asymp w$）。考察一条交替的 $2m$ 圈：标签内边 $G(2w)$，相邻标签间是跨面传播子。对切向作 Fourier 变换（半连续模型）：

* **不加校正**（只取 $u=0$，即只用 $U\cdot\Theta U$）：分量值 $=2^{-m}\sum_{j\in\mathbb Z^2\setminus0}|j|^{-m}e^{-4\pi m|j|/N}$。$m\ge3$ 时它趋于 $2^{-m}Z_{\mathbb Z^2}(m)$，是 $\Theta(1)$，**没有负幂**；$m=2$ 时约为 $\tfrac\pi2\log N$。来源是 $U\cdot\Theta U\supset c|\Phi|^2R$，$\Phi$ 为尺度 $R$ 的低模，$|\Phi|^2\sim1/R$。这一项像 $\chi^2$ 变量，矩按 $b!$ 增长。所以对未校正的交叠，$b\ge N^{C\epsilon}$ 时定理不成立。
* **加校正后：** 在实空间，切向距离 $t\gg K_0w$ 时 $G(X,t)$ 对 $X$ 光滑，$\sum_ua_w(u)G(X_0+u,t)=O((CK_0w/t)^{K_0})$。因此圈中相邻标签必须在切向 $wN^{o(1)}$ 之内，分量值 $\lesssim N^{2-m}(\log N)^C\le N^{-m/3}$。
* **细标签：** $H$ 消去跨面光滑核，只剩同侧近对（尺度 $d$），分量值 $\lesssim(d/W)N^{2-m}$。

**结论。** `slow/doublet.md` (5) 在高斯模型中成立；`slow/exchange.md` (4) 的负幂**依赖平移校正 $J$**。在证明中，$J$ 只通过 L9 的保留粗标签（许多孤立点）起作用，所以 L10 是必要步骤，不能省去。

## 与原页不同之处

1. 行核换成一般容许行核（L1）；频带版不需要另作论证。
2. 连通分解写成精确恒等式（L3），并指出单块为零。
3. $V_\alpha$ 定义为侧历史的上确界（L6）。原页忽略了当前块结构依赖于对侧的拆分。
4. L8 的载荷按位置权核对，不用第二批 $h$。
5. L9 的乘积插入需要 I2 的 $p^2$ 版本。
6. 定理加了门槛 $N_0(\epsilon)$；$\epsilon>\sigma$ 由粗界处理。

## Lean 路线

以下六条概述替代路线。逐块合并与位置求和见 `Mirror.Merge.grouped_record` 和 `Mirror.Block.Input.term_sum`，有号项见 `Mirror.Estimate.fixed_record`。L11 形式化时只用两个切向阈值，见下节。

1. **已证。** 连通分解 `Mirror.expo_over`（`Mirror/Linked.lean`），分量计数 `Mirror.component_count`（`Mirror/Pairing.lean`）。计数对标签数归纳，不需要 L4 的分类求和。
2. **逐块合并。** 固定每枚标签的切向 $W$ 格盒后，对每个累积量单独合并，不对整个分量合并。端点按「镜面同侧、同一区域」分组，$\operatorname{free}$ 只与同组比较。L5 直接用 `Source.separated`：把一组整体平移，取 $\gamma=\delta_0-\sum_ac_a\delta_{t_aw}$，$w=(1,2,4)$ 与九个方向都不正交。
3. **计费。** 把各组移到相距很远处，历史不变，`cost_energy` 可直接用，能量按组相加。对细位置用 Cauchy 分成前后两份平方和，再用 `position_sum`，不需要 L8 的双份计费。同侧且直径小的块至少含一枚粗端点，按直径分类用 `class_sum`。
4. **强孤立。** 沿 $e_2$ 或 $e_3$ 与其余标签相距 $\ge WN^\lambda$ 的标签。取多数的一个方向，各标签落在互不相交的平板中，由 `moved_size` 逐板相乘得到增益。粗标签两端落在不同的矩中时，用格点上的 Lagrange 插值把 $\sum_ua(u)f(u)g(u)$ 化成一端消矩的项。
5. **二维计数（L11）。** 用一层代替第二段。取尺度 $\lambda_0<\dots<\lambda_q$，由抽屉原理选一个 $i$，使从 $\lambda_i$ 到 $\lambda_{i+1}$ 合并的簇至多 $m/q$ 个。对簇的指数，单枚为 $+1$，两枚为 $0$，三枚以上为负。单枚或两枚的簇若在 $e_2,e_3,e_2+e_3$ 之一孤立，多更新一次得 $N^{-c\lambda_i}$；若三个方向都受阻，`along_bound` 给出秩 $\ge\tfrac54$。余量由 $\lambda_0$ 决定，$\sigma,\delta\ll\lambda_0$，$K_0\gg1/\lambda_0$，不再依赖 $0.176$。
6. **深度可比（L12）。** $m=2$ 时取 $\delta'\le\epsilon$，$W$ 换成较大的深度。切向距离 $D\ge N^\epsilon$ 时，粗标签的增益 $D^{-K_0/2}$ 对 $D$ 可和，不需要第二段。深度不可比的细标签沿 $e_1$ 孤立，增益 $N^{-\epsilon k/2}$。

接口 `Layers` 已加两个条件：不同层的深度相差至少一倍，否则层数可与 $W$ 同阶，陈述不成立；格胞边长 $d\le\max(1,b\,w\,n_w^{-\epsilon})$，否则单枚细标签可达 $N^{1}$ 量级。

### L11 的形式化

`Mirror.Weak.estimate`（`f34f41d6`）证明 [WeakEstimate](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/Decay/Deficit/Mirror/Case.lean)。写 $X=R/W$，$m$ 为标签数。取 $q=q'=10^9$，$\kappa=s=10^{-11}$，$C=6$，$\delta=10^{-6}$，$\eta_1=10^{-4}$。允许的最小格盒比在 $K,b$ 等常数之后选取。

1. 按每枚标签第一端点的 $W$ 格盒分组。切向阈值取 $Y=X^{10^{-9}}$ 和 $V=X^{1/100}$。令 $E$ 为例外标签集，$H$ 为有一个切向坐标孤立的标签集，大小均小于 $m/10^9$。令 $T$ 包括满足下列任一条件的标签。其一，切向坐标之和与其他标签的差都至少为 $V$。其二，有另一枚标签与它的两个切向坐标分别相差至多 $Y$，其余标签与它的第一切向坐标相差至少 $V$。两种条件分别给出单点簇和两点簇。`Cluster.unique` 保证不同簇互不相交。除去含有例外标签的簇，余下的簇集记为 $\mathcal U$。
2. 两个尺度的秩下界分别为 $2m-2|E|-|H|$ 和 $m-|E|+\tfrac76(m-|E|-|H|-|T|)$。若 $16|T|\ge m$，取第一个秩界和每簇一次的增益。否则取第二个秩界。`Weak.paid` 给出
   $$
   X^{2.000002 m}\le \operatorname{price}(X,x)\,X^{|\mathcal U|/10000}.
   $$
3. 对连通分拆，每簇指定一块同时含簇内和簇外端点的累积量。`Weak.geometry` 只在系数非零的样本上检验这一条件。簇内直径至多 $WX^{1/2000}$，与簇外的一个法向投影之差至少 $6L$，其中 $L=WX^{1/1000}$。
4. `Weak.Range.history` 在 $W$ 的层数以内把两侧平移分开，用原来的位置估价。其余层在真实位置上更新。未到簇直径的上界时，所有槽都有尺度余量。到达后，跨簇的块必须更新簇内的槽。不同簇占用不同槽，故每簇可取出 $X^{1/10000}$。`Weak.record` 将额外尺度产生的费用和 $R/L$ 的幂合并，保留 $R/W$ 的原指数。
5. `Weak.slice_bound` 按分拆、固定格盒的样本求和。`Weak.crowded` 再对格盒求和，`Weak.power` 吸收标签数与合并的多项式费用，得到上述 $\delta$。使用的层数可以为零。

## 原手稿的未决项

* 高斯核对是解析的幂次计数，数值脚本没有跑完。没有覆盖含高阶块的一般圈结构。
* L11 原先的 $5/4$ 及 $0.176$ 的余量没有单独核实。上述形式化直接给出所需的分量估计。
* L12 的「深度可比」一项在原手稿中只写了要求的不等式。形式化用 `Mirror.Restrict.result` 限制到活跃层，再按切向距离分壳求和，见 `Mirror.Pair.result`。

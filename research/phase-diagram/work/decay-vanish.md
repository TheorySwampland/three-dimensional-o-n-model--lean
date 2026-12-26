# 三分量以上的轴向二点在红外单位下消失

目标是第 1 项的 $N\ge3$，即对每根轴 $i$，沿所有正整数 $R\to\infty$ 有 $R\,G_{\pi_N}(Re_i)\to0$。已由 [`Result.axial_at_star`](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/Decay/Result.lean) 证明，提交 `442d6a65`。下文的初始拆解、未证标注及行数预估保留作历史记录。现行接口见[总表](decay.md)。

`Chain.colour` 与 `Selector.exhausted` 给出二荷核取等。`Selector.Output.selected` 由它导出相邻比值、光滑响应和均方替换。`Selector.selected` 在反设 `Combine.Quadratic` 下提供全部三项，再由 `Far.Mixed.second` 取得两条远腿下界。`Backward.Double.axial_decay_of_second` 消去反设，见 `Result.axial_of_boundary`。

数学依据是题源 `4730c9d` 的 `research/ising-to-o-n/work/`。下文页名都相对这个目录，`NG/` 表示 `non-gaussianity/`。主页是 `NG/summable/vanish.md`。多数来源页只核对了陈述、引用和前提，没有逐行复核证明。行数由已形式化的同类页折算，没有试写，只能当量级用。标“改写”的步骤不在原页中，动手前须先复核。

## 结论

* 没有找到短证。最省的完整链约 **7.7–11.6 万行**，其中约 0.7–1.1 万行与[严格幂次](decay-strict.md)共用。
* 链条不需要额外假设。反设 $\limsup Rg_R>0$ 以后，W 是定理，全部大半径都是二荷纪录。不用快纪录无穷多、$\beta_*=\beta_c$ 或 $N\le4$。
* 推荐的收尾不是 `vanish.md` 的三重对数分割，而是把 `NG/summable/tower.md` 的论证限制到上述反设下。每次跨越只付固定常数，所以 `strip`、`duration`、`group`、`power`、`third`、`charge` 和 `orbit` 的后两节都不需要。
* 建议先证第十一节的 `false_of_crossing`，把第五至十节的输出作为前提隔开。

## 查过的其他路线

| 路线 | 结果 |
| --- | --- |
| `Stiffness/Planar/Growth` 的 XY 证法 | 不能照搬。它的核心 `NonGaussian.Threshold.records_of_vanishing` 建在 `NonGaussian/` 上，绝大多数文件写死 `SpinConfiguration 2`。`HANDOFF.md` 指出首越下界用了 XY 的角关联单调性，一般 $N$ 没有对应。 |
| `stiffness_law`（零磁化时刚度为零） | 与反设相容，无质量自由场的刚度也为零。 |
| `FixedCenter/Large/{Wick,Sign,Plane,Charge}` | 只给单符号的 Wick 比较和虚转角界，没有四荷接触的下界。可作零件。 |
| `NG/summable/four.md`（四阶累积量平方可和）代替绝对可和 | 不够。它只给 $\sum_{J/2\le j\le J}(A/R)^2\le o(J)$，与 $a_4\ge J^{-o(1)}$ 不矛盾。 |
| 不带场的接触界 $(A/R)^2\lesssim D\log R$ | 不够。只给 $\sum a_4(j)^2/j<\infty$，第十一节需要 $1/\sqrt j$。 |
| `NG/summable/interval.md` 代替 `triangle.md` | 不够。费用是 $\log^2$，折半次数只能控到 $o(\log^2J)$。 |
| $N=3,4$ 直接用 `strict.md` | 成立，但快纪录的四阶亏损一项就有 11–18 万行。它若先完成，本页只剩 $N\ge5$，链条不变短。 |

## 记号

$z=s^1+\mathrm is^2$，$X=\sqrt2\,s^1$，$V(f,g)=\langle z_f\bar z_g\rangle$，$V(x)=V(0,x)=\tfrac2NG(x)$，$K(x)=\langle z_0^2\bar z_x^2\rangle$，$g_R=V(Re_1)$，$b_R=K(Re_1)^{1/2}$，$u_j=b_{2^j}/(\sqrt2g_{2^j})\in(0,1]$，$Q_R=[-R,R]^3$。
$$
 S_p(f,g)=V(p,f)V(p,g)-\tfrac12\langle z_p^2\bar z_f\bar z_g\rangle,\qquad
 a_k(h)=\frac{\langle z_0^k\bar z_h^k\rangle}{k!}.
$$
固定环带 $0<\alpha<\beta$ 和大常数 $C_*$。$\mathcal H_R$ 是支在 $\alpha R\le|x|\le\beta R$、$V(0,h)=1$、$0\le h\le C_*/(R^3g_R)$ 的窗，$m(j)=\inf_{h\in\mathcal H_{2^j}}a_4(h)\in(0,1]$。

反设 (H)：$X_n/n^2$ 不趋于零，$X_n=$ `susceptibility ν n`。以下各节都可在任何 `Threshold.BoundaryState β ν`、$N\ge3$ 上陈述，不限于 $\beta_*$。有限图不等式经 `Threshold.periodic_limit`（已有，$N\ge2$，$\beta>0$）从偶周期盒传到态上。自由盒只在 $N\le4$ 可用，不要走自由态。

## 一、反设的直接推论（Frame）

**需证** 1000–1500 行。来源 `NG/plateau/drift.md`「全部充分大的半径可用」，`continuity/ergodic.md`，`NG/elliptic/forecast/gram.md`「两份角度」。

1. $X_n\ge cn^2$。**已有** `Stiffness.quadratic_of_not_tendsto`（只读数列）与 `BoundaryState.scale`。
2. 红外单位的场极限是牛顿高斯场。**已有** `OrderedPhase.exists_gaussian_limit_of_two_le`（$N\ge2$，遍历态），遍历性由 `BoundaryState.pure` 和 `ergodic_of_pure`。`vanishingFourth_of_quadratic`、`VanishingFourth`、`tendsto_fourthCumulant` **只有 $N=2$**，要在原处推广。
3. **输出 P1：** 存在 $a>0$ 使 $|x|\,V(x)\to a$（$|x|\to\infty$，对方向一致）。平滑后用跨空带差分撤去平滑。差分用 `Harmonic.Prediction.estimate` 与 `Estimate.predict`，**已有**，单点空间任意，反射正性由 `Threshold.signed_input`。
4. **输出 P2：** 任意有限个 $R^{-5/2}$ 单位的光滑磁窗，全部混合矩收敛到协方差 $a/|x|$ 的高斯矩。
5. **输出 P3：** $K(x)\ge V(x)^4$，故 (H) 下 $b_R\ge cR^{-2}$。给定平面外坐标后用 `XY.fourier_power_le`（**已有**，取二次幂），再用半径不超过一和 Jensen。这代替 `NG/twoplane/current.md` 与 `ward/peak.md`。

## 二、有限图工具（Graph）

**需证** 5300–8400 行。任意有限零场铁磁图，耦合非负。

1. **平面荷源稳定。** $\langle\exp(\sum x_az_{f_a}+\sum y_b\bar z_{g_b})\rangle\ne0$ 于 $\Re x_a,\Re y_b>0$，$f_a,g_b\ge0$。**已有** `LeeYang.partition_ne_zero`：取轴 $e_1$，横向虚部为 $\Re(x-y)e_2$，条件 $\|q_i\|<\Re h_i$ 恰是右半平面。同号 Rayleigh **已有** `Tilt.rayleigh_causal`（一般 $N$）。系数非负、两组变量的联合稳定和传极限需证 450–750 行。
2. **符号。** $S_p$ 半正定，$S_p(f,g)\ge0$（$f,g\ge0$），及 `NG/traceaxis/exchange.md` (1)。500–900 行。
3. **删行。** $|M(Pz_v)/M(P)-V(v,W)|\le\sqrt{k\,S_W(v,v)}$，$M(P)=\langle Pe^{\bar z_W}\rangle$，$P$ 是 $k$ 枚正标记，$v\ge0$，$S_W(v,v)=V(v,W)^2-\tfrac12\langle z_v^2\bar z_W^2\rangle$。来源 `NG/replica/coefficient.md` (1)。只要 $v\ge0$，可用有理 Pick 函数在正半轴的凹性代替行列式表示（改写）。400–700 行。
4. **根的算术几何平均。** $a_k(q)/a_k(W)\le\lambda^k$，$\lambda=\langle z_0^k\bar z_q\bar z_W^{k-1}\rangle/\langle z_0^k\bar z_W^k\rangle$。来源 `NG/replica/ward.md` (2)。150–250 行。
5. **多桥与实际时间。** $k$ 条指定普通桥的正测度 $\Pi_k$、余下平方半径 $q$、切口与反向拼接，$\int T_x\,d\mu_{ij}=\tfrac12\langle z_iz_j\bar z_x^2\rangle$，同点各桥时间的 Dirichlet 律。来源 `NG/traceaxis/active.md`「普通链的绝对时间」，`NG/reconnect/pin.md` (3)(4)，`NG/tensor/cut.md` (1)，`NG/reconnect/transverse.md` 的二次交替切口。`Predict.openPath`、`openKernel` 只有单桥总权，没有时间。3800–5800 行。

## 三、逐腿界（Leg）

**需证** 5600–8900 行。前两条与[严格幂次](decay-strict.md)第三、四节是同一接口，只做一份。

1. **标签交换。** $\sqrt{C_AC_B}\le\sum_{j\in B}\sqrt{C_{A-i+j}C_{B-j+i}}$ 及同点双抽取。1800–3000 行。也可由第二节第 1 条直接得到，见 `NG/tensor/coarse.md` (1)、`NG/reconnect/exchange.md`，估 900–1400 行。
2. **逐腿界。** $C(P)\le C_n\prod_{\text{普通}}\sqrt{g_{cd_i}}\prod_{\text{双荷}}B(d_i)$，$B(d)=\max_{l\le d}(l/d)^\rho b_l$，$d_i$ 是最近距离。来源 `large-charge/tensorhardy.md` (8)–(10)，`NG/twoplane/envelope.md` (1)。(H) 下辅助距离直接取 $cd_i$。2300–3500 行。
3. **窗与远腿。** 普通窗当单腿，同号远腿 $C(P)\lesssim\prod W_w\prod b_r(r/d_i)^\rho$。来源 `NG/offdiagonal/window.md` (1)(3)，`NG/arrival/remote.md` (1)–(3)。1500–2400 行。

## 四、全部半径合格与张量链（Chain）

这里绕开 `NG/tensor/` 的十五页原链。目录 `Decay/Chain/`，接口在 `Definition.lean` 与 `Input.lean`。以下是改写后的论证，已在纸面核对，不在原稿中。

**输出 C1（已证）。** `Chain.regular`：`IsFree`（牛顿核与 Wick，由 P1、P2 供给）推出对每个 $\rho'>1$，一切大 $R$ 都是指数 $\rho'$ 的二荷纪录。用 `Tensor.double_lower`、`Growth.tensor_average`、`Growth.tensor_separated`、`Current.exists_record`。

### 词与单位

固定一个内部平面 $(i,j)$，$z=s^i+\mathrm is^j$。普通标签除以 $\sqrt{g_R}$，双荷除以 $b_R$，记 $Z$、$U$，共轭记 $\bar Z$、$\bar U$。位置以 $R$ 为单位。$G(x)=1/|x|$。`read W R` 是词的均值，先令 $R\to\infty$。窗 `well ε` 是 $w_\epsilon=-\frac1{4\pi}\Delta\chi_\epsilon$，$\chi_\epsilon$ 在 $|x|\le\epsilon$ 为一、在 $|x|\ge2\epsilon$ 为零。它与调和函数配对为零，与 $G$ 配对为一。

* **残值** $\bar R(q)=Z(w_\epsilon(\cdot-q))\bar U(q)$，$R(p)=\bar Z(w_\epsilon(\cdot-p))U(p)$（`taken`）。
* $\alpha_R=\frac12\langle Z(w_\epsilon)Z(w_{\epsilon'})\bar U(0)\rangle$（`coefficient`）。
* $E(p,q)=\langle R(p)\bar R(q)\rangle$，$K(p,q)=\langle U(p)\bar U(q)\rangle$，$A(p-q)=E(p,q)/(4\alpha^2G(p-q))$，$B(p;q,q')=\langle U(p)\bar R(q)\bar R(q')\rangle$，$\beta=B/(8\alpha^3G(p-q)G(p-q'))$。

### 1. 有界（Bounded）

相互距离至少 $\delta R$、在半径 $LR$ 的盒内、总权有界的标签组成的词，均值一致有界。逐格点展开窗，用 `Growth.table_separated`（取 C1 的 $\rho'$）及固定倍率上的比较。`Chain/Clear.lean` 把区域互不相交的词化为这种情形。

### 2. 下降（Descent）

取一个法向（坐标面或面对角面），$\Phi$ 在面下，$Q$ 在面上，$V$ 为沿法向移动 $w$ 步的平移。写 $h(k)=\langle\Phi,V^kQ\rangle$。反射型 $V^k(1-V)^n$（$k\ge1$）半正定，且对单个向量 $m_k=\langle Q,V^kQ\rangle$ 有恒等式 $\sum_{i\le n}\binom ni\Delta^im_{n-i}=m_0$，各项非负，$\Delta^i$ 是带正号的 $i$ 阶差分。取 $i=n-1$ 得 $n\,\Delta^{n-1}m_1\le m_0$。对 $\Phi,Q$ 用 Cauchy：
$$
 |h(k)|\le\sum_{i=1}^n\binom ni|h(k+i)|+\frac{\|\Phi\|\,\|Q\|}{n+1}\qquad(k\ge1).
$$
所以 $h$ 在全部远移动处小，则在起点小。界有固定的函数关系，只依赖 $\|\Phi\|\|Q\|$ 的上界。

### 3. 薄层原理（Slab）

$O$ 在 $|x_a-t|\le\delta R$，词 $W=W_-W_+$ 的标签在 $x_a\le t-2\delta R$ 或 $x_a\ge t+2\delta R$。若 $O$ 关于另一轴 $a'$ 的单侧反射平方趋零，则 $\langle OW\rangle\to0$。先把 $W_+$ 沿 $e_a$ 右移很远，再沿 $e_a+e_{a'}$ 移动，$W_-$ 沿 $-e_a$ 再沿 $-e_a+e_{a'}$ 移动。每次移动都是上一节的一个半群。足够远以后，有一张 $x_{a'}$ 面把 $O$ 与 $W_\pm$ 隔开，用反射 Cauchy 得零。然后逐次用下降退回。途中只用到 $W_-O$、$OW_+$、$W_-W_+$ 的反射平方有界，均由第 1 节给出。要写成定量形式：给定这些界，对每个 $\eta$ 有 $\zeta$，反射平方至多 $\zeta$ 推出 $|\langle OW\rangle|\le\eta$。$O$ 可以是词的有限实线性组合，常数是空词。

这代替 Wightman 重构和局部零向量定理。

### 4. 分别调和（Null）

$\varphi\in C^2_c$，支撑与词 $W$ 的各区域不交，则 $\langle Z(\Delta\varphi)W\rangle\to0$。

* 按格点展开 $W$ 中的窗，只需对标签都在格点上的词证明一致的界。反设后取子列，使各位置 $x_k/R\to p_k$，$p_k$ 互异且离开 $\operatorname{supp}\varphi$。
* 坐标都不与某个 $p_k$ 相同的点 $u$ 有三个轴可用。若某一轴上 $u_a\ne p_{k,a}$ 对所有 $k$ 成立，在 $u$ 的小方块内用薄层原理。$O=Z(\Delta\varphi)$ 的单侧反射平方由牛顿核趋零（`Tensor.laplacian_sum_small`）。
* 三轴都被挡住的点在有限格 $\prod_a\{p_{k,a}\}$ 中。在其半径 $\eta$ 的球内截断，$\Delta(\varphi\chi_\eta)$ 的高度 $O(\eta^{-2})$、体积 $O(\eta^3)$，由有界性代价 $O(\eta)$。

所以 `Input.Null` 不需要成团条件，只要区域不交。

### 5. 展开（Expansion）

$u$ 与各 $c_k$ 的坐标都不同。词 $W$ 在 $c_k$ 处为一枚双荷、一枚残值或一枚普通标签，则
$$
 \langle Z(u)W\rangle-\sum_kG(u-c_k)\langle Z(w_{\epsilon'}(\cdot-c_k))W\rangle\to0 .
$$
先用均值性质把点 $u$ 换成小径向窗 $\varrho$（差的反射平方趋零，用薄层原理）。取 $\varphi=-\frac1{4\pi}\bigl(1-\sum_k\chi_{\epsilon'}(\cdot-c_k)\bigr)\chi_M\,G*\varrho$，用第 4 节。

* 远处截断的窗高 $O(M^{-3})$，分成六个坐标扇区后反射平方 $O(M^{-1})$。
* $c_k$ 附近余下 $-\frac1{4\pi}\Delta[\chi_{\epsilon'}(G*\varrho-G*\varrho(c_k))]$，高度 $O(1/\epsilon')$、体积 $O(\epsilon'^3)$。由第 4 节，读数在 $\epsilon,\epsilon'$ 改变时不变，故令 $\epsilon'=8\epsilon\to0$。逐腿界给 $O(\epsilon^{3/2-\rho'})$（双荷）、$O(\epsilon^{2-\rho'})$（残值），$\rho'<3/2$。

### 6. 系数的上下界（Positive）

上界即有界性。下界把 `Growth.tensor_average` 的壳和写成积分，对几乎所有 $(u,v)$ 两次用第 5 节，$\langle Z(u)Z(v)\bar U(0)\rangle\to2\alpha G(u)G(v)$，控制收敛。所以 $\alpha_R\ge a>0$ 对一切大 $R$ 成立，从而 $\epsilon\,b_{\epsilon R}/b_R\le C$，$C$ 与 $\epsilon$ 无关（先 $R\to\infty$）。

### 7. 两次取腿是常数（Constant）

$O_\epsilon=Z^{s}(w_\epsilon)Z^{s'}(w_{\epsilon'})U^{t}(p)$，$\epsilon'=4\epsilon$，或 $O_\epsilon=Z^s(w_\epsilon)Z^t(p)$。由第 6 节，$O_\epsilon$ 在自身尺度的反射平方一致有界。`Harmonic.Prediction.Estimate.predict` 给出距离 $d$ 处中心化反射平方 $O(\epsilon/d)$。薄层原理给 $\langle O_\epsilon W\rangle-\langle O_\epsilon\rangle\langle W\rangle=o_\epsilon(1)$，而左边由第 4 节与 $\epsilon$ 无关，故为零。这代替真空唯一性和 $d\equiv1$ 的谱论证，也代替多腿留数引理。

### 8. 同号残值为零（Exclude）

$\langle Z(w_\epsilon(\cdot-p))U(p)\,\bar Z(w_\epsilon(\cdot-q))\bar U(q)\rangle\to0$，不用第三个颜色。记它为 $w\ge0$。在 $p$ 旁距离 $\delta$ 处放 $Z$ 一枚、$\bar Z$ 两枚，在 $q$ 旁放 $Z$ 两枚、$\bar Z$ 一枚，都乘 $\delta$。第 5、7 节给出 $R\to\infty$ 再 $\delta\to0$ 时
$$
 \Bigl\langle U\bar U\prod(1+a_kZ)\prod(1+b_l\bar Z)\Bigr\rangle\to K+4ab\,E+a_1b_2\,w+4\alpha^2a^2b^2 .
$$
`LeeYang.partition_ne_zero` 使左边在 $\Re a,\Re b,\Re a_1,\Re b_2>0$ 时非零。若 $w$ 不趋零，取 $ab=\mathrm i\tau$，则 $a_1b_2=-(K+4\mathrm i\tau E-4\alpha^2\tau^2)/w$ 不在 $(-\infty,0]$，可由两个正实部的数相乘得到，矛盾。多项式对 $a_1$ 是一次的，所以不需要 Hurwitz。一般词由 $q$ 取 $p$ 的镜像和薄层原理得到。

### 9. 星形不等式（Star）

一枚 $U(p)$，$m$ 枚 $\bar U(q_k)$。在每枚双荷旁放 $M$ 枚系数为 $a/M$ 的合适符号标签，$M\to\infty$。$P$ 为此词，$Q$ 把 $U(p)$ 换成 $Z(p)$。除以 $\prod\alpha a_k^2$，$w_k=1/a_k$，
$$
 P=\alpha b^2+\tfrac b\alpha\sum E_kw_k+\tfrac1\alpha\sum K_kw_k^2+\tfrac1{\alpha^2}\sum_{k<l}B_{kl}w_kw_l,\qquad
 Q=b+2\sum G_kw_k .
$$
$\Re(P/Q)\ge0$。取 $w_k=\mathrm i\omega_k$，$b\to-2\mathrm i\sum G_k\omega_k$，$\omega_k$ 为任意实数，得 `Input.star` $\le o(1)$。令 $u_k=G_k\omega_k$，除以 $4\alpha$：
$$
 \Bigl(\sum u_k\Bigr)^2-2\sum u_k\sum A_ku_k+\sum\frac{K_k}{4\alpha^2G_k^2}u_k^2+\sum_{k\ne l}\beta_{kl}u_ku_l\le o(1).      \tag{S}
$$

### 10. $A\equiv1$（Rigid）

**只需轴向位移。** $Y(p)=R(p)-2\alpha Z(p)$。由第 5、7 节，$\langle Y(p)\bar Y(q)\rangle\to4\alpha^2(A-1)G(p-q)$。$q$ 为 $p$ 的镜像时左边非负，故轴向位移有 $A\ge1$。若轴向位移已有 $A\le1$，则 $Y$ 的每个单侧反射平方趋零。任意 $p\ne q$ 有一张坐标面隔开两点，反射 Cauchy 给 $\langle Y(p)\bar Y(q)\rangle\to0$，即 $A(p-q)=1$。因此轴外位移不需要单独的下界。

**标记。** 用 `Growth/Chain` 的开链测度，两端 $a$ 在原点附近，$b$ 在远处。$s_x\in[0,1]$ 是 $x$ 处的占用。已有 $\int s_x=\frac12\langle\bar z_x^2z_az_b\rangle$，$4\int s_xs_y\ge|\langle z_x^2\bar z_y^2z_a\bar z_b\rangle-\langle z_x^2\bar z_y^2z_b\bar z_a\rangle|$，以及三点的 `mixture_odd`，后者允许重复的格点。标记 $X$ 在一个格点 $y_0$，$|y_0|\sim s_0$。$W_i$ 在 $\pm s_ie$ 附近边长 $\kappa s_i$ 的小方块上平均，$s_0\ll s_1\ll\dots\ll s_n$。按一阶矩归一。

**第一步。** 对尺度上的概率 $p$，$\mathbb E X\to1$，$\mathbb EXW_i\ge A_i-o(1)$，反向次序因 $G(y_0)\gg G(y_i)$ 消失。三阶矩由展开式，链的次序只剩 $y_0,y_i,y_{i'}$，中间是较小的尺度，$\mathbb EXW_iW_{i'}\le\beta_{ii'}+o(1)$。$X$ 只出现一次，所以
$$
 A_p^2\le(\mathbb EX)(\mathbb EX W_p^2)\le\sum_{i\ne i'}p_ip_{i'}\beta_{ii'}+C\sum p_i^2+o(1).
$$
(S) 取 $u=p$ 给 $\sum_{i\ne i'}p_ip_{i'}\beta_{ii'}\le2A_p-1+C\sum p_i^2+o(1)$。所以 $(A_p-1)^2\le C\sum p_i^2+o(1)$，并且 $\sum_{i\neq i'}p_ip_{i'}\beta_{ii'}\ge1-o(1)$，当 $\sum p_i^2\to0$。中心从 $y_i$ 换到固定点只移动方块 $O(s_i/s_{i'})$，由平均和有界性可略。

**第二步。** 轴向位移 $v$，标记 $P$ 在格点 $v$，只出现一次。(S) 取 $u=q+\lambda\delta_v$，用第一步，$2\lambda(\beta_q(v)-A(v))\le O(\lambda^2)+o(1)$，故 $\beta_q(v)\le A(v)+o(1)$。Cauchy 给 $A(v)^2\le\mathbb EPW_q^2\le\sum_{i'}q'_{i'}\beta(i',v)+o(1)$，$q'_{i'}$ 是 $W_q^2$ 中较大尺度的权，中间的标记是较大者。对 $q'$ 再用上一式，$A(v)^2\le A(v)+o(1)$，即 $A(v)\le1$。

**从平均到一点。** 第二步得到的是 $v$ 在 $te_a$ 附近小壳上的平均。设 $\Phi$、$Q$ 分居一张面的两侧，离面距离至少 $gR$，$V$ 为沿该面法向的一格平移。反射正性给 $\langle\Phi,V^k(1-V)Q\rangle^2\le\langle\Phi,V^k(1-V)\Phi\rangle\langle Q,V^k(1-V)Q\rangle$，又 $\int s^k(1-s)d\mu(s)\le\mu/(k+1)$，故 $k\sim gR$ 时一步的变化至多 $C/(gR)$，移动 $\kappa R$ 格至多变化 $C\kappa/g$。$p$ 与 $q=p+te_a$ 既被法向 $e_a$ 的面隔开，也被法向 $e_a+e_b$ 的面隔开，横向移动 $e_b$ 等于沿 $e_a+e_b$ 走一步再沿 $-e_a$ 走一步，所以 $q$ 的任意小移动 $w$ 都只改变 $\langle R(p)\bar R(q+w)\rangle$ 至多 $C|w|$，$R$ 大时一致。常数依赖残值的尺度 $\varepsilon$，所以先固定 $\varepsilon$ 取壳的半径，再用第 4 节把平均中的残值换到更小的尺度。（`Chain/Residue/{Shift,Slide,Axial,Continuous,Link}.lean`，`Chain/Endpoint/Axis.lean`。）

**同一小方块内的两枚标记。** 需要 $\mathbb EXW_i^2\le C$，$\mathbb EPW_i^2\le C$。

* $y\ne y'$：`mixture_odd` 后用 `Growth.table_separated`，$d_y=d_{y'}=|y-y'|$，其余距离与 $s_iR$ 可比。C1 给每枚的费用 $\lesssim b_{s_iR}(s_iR/|y-y'|)^{\rho'}$。$2\rho'<3$，故 $\sum_{y,y'}(s_iR/|y-y'|)^{2\rho'}\lesssim(\kappa s_iR)^6$，与 $R$ 无关。
* $y=y'$：$s_y^2\le s_y$，所以 $\int s_xs_y^2\le\int s_xs_y$。权 $c_y\lesssim(R^3b_R)^{-1}$，对角项合计至多 $\max_yc_y\cdot\mathbb EXW_i=O((R^3b_R)^{-1})\to0$，因为 $b_R\gtrsim R^{-\rho'}$。二阶矩的上界同样由 `table_separated`。

### 11. 输出 C2

* **一点残值。** $Y(p)$ 的反射平方趋零，故对任意词 $\langle Z(u)\bar U(q)\cdots\rangle$ 中取在 $\bar U(q)$ 处的腿等于 $2\alpha\bar Z(q)$。对标签数归纳即得一个平面内的全部链式。
* **二点界。** $\langle U(p)\bar U(\theta p)\rangle$ 在 $\alpha{:}Z^2{:}$ 上的投影给 $K\ge2\alpha^2G^2$，(S) 取 $m=1$ 给 $K\le4\alpha^2G^2$。
* **其他颜色。** 对 $T=E_{ab}+E_{ba}$，$c\ne a,b$，$\langle x_cd_Tx_cd_T\rangle$ 的残值 $p$ 与 $\langle x_ad_{ab}x_cd_{bc}\rangle$ 中错误配对的残值 $q'$ 都是同号单项式的矩，由 `HasPositiveSpinMoments` 非负。绕一轴转 $45^\circ$ 的不变性把 $p+q'$ 化为第 8 节的 $w$，故两者为零，$[X_c$ 取在 $D_T]=\alpha X_{Tc}$ 对全部 $T,c$ 成立。混合平面的词还需要有界性。颜色分成两块、$T$ 都连接两块的词，由旋转后同平面词展开成非负单项式之和控制。含奇圈的混合词（例如 $E_{12},E_{23},E_{31}$）仍缺这个界。

## 五、二荷余核消失（Selector）

**需证** 约 7000–10000 行（原链 12500–17000 行）。来源 `NG/plateau/selector.md`。`tube.md` 的弱极限权、`mirror.md` 的逐权归纳和 `NG/coloring/limit.md` 都不再需要，一切在有限图的圈上读，先送体积，再送 $R\to\infty$，最后送柱宽。

**输出 S：** $K_\infty=G^2$，$\alpha=1/\sqrt2$，所以 $u_{j+1}/u_j\to1$，并且
$$
 \lim_{\epsilon\to0}\limsup_{r\to\infty}\|D(v)-Q_\epsilon(v)\|_{L^2}=0,
$$
$D(v)$ 是张量窗，$Q_\epsilon(v)$ 是平滑磁窗的 Wick 平方。

不能省。`NG/arrival/project.md` (2)、`square.md` (8) 和 `NG/replica/reserve.md` (2) 都用后一式。反射正性加 C2 也推不出它：独立的高斯张量余场与这些不等式相容。

`Combine.Constant` 用到三项：内尺度的 `Far.Replace`，两端尺度的 `Ratio.Smooth`（只需 $k=0$），`Ratio.Steady`。三项都由 $K_\infty=G^2$ 推出。试过两条绕行，都不成立。

* **以 $z_0^2$ 为起端重做三角估计。** 要控制相对变化 $|c_b-c_a|/c_a$，$c_l=\tfrac12\langle z_0^2\bar w_l^2\rangle$。单步界中余场只给 $\sqrt{\text{四阶亏损}}$，不可和。绝对界 $c_a-c_b\lesssim m\log(2+n+1/m)$ 仍成立，但 $c_a\to0$ 时不够。
* **稳定多项式。** 只用一对二荷和普通腿时，未排除 $2\alpha^2G^2\le K\le4\alpha^2G^2$ 内的值（数值检验，非证明）。

配荷时把点对按距离排成一列，逐对合并，平局用固定编号打破。引理一至三中的簇换成各步的连通分支，证明不变。引理二中的树可对分支归纳构造：合并 $A,B$ 时边长至少为当前点对的长度 $\ell$，若内部边的倒数积至多 $S(A)\,\ell^{|A|-1-e(A)}$，则合并后同式成立。严格的分支在 $a^{-2}\sum_j$ 的代价下并入核 $|u|^{-1}+a(w^1_j+w^2_j)$，$w^1_j$ 是二进壳 $|u|\sim2^{-j}$ 上的 $|u|^{-1}$，$w^2_j=2^{-j}|u|^{-2}\mathbf1_{\{|u|\ge2^{-j-1}\}}$，所以只需一条树积分引理。

### 记号

$L$ 是一枚圈的定标占用，$d$ 是单圈及其上一点的权，$L_d(v)=\int v(x)d(L,x)L(dx)$，$\theta=N/2$。取坐标反射 $\vartheta$ 和支在一侧、离面距离至少 $d_0$ 的光滑窗 $v\ge0$，写
$$
 \Lambda(d,d')=\mathbb E\sum_\gamma (L_\gamma)_d(v)\,(L_\gamma)_{d'}(v^\vartheta),\qquad
 C=\theta\alpha^2\iint v(x)G(x-y)^2v^\vartheta(y)\,dx\,dy .
$$
对一侧的权也把 $\Lambda$ 看作 $(L,x)$ 上的正测度。$\Lambda(1,1)=\frac N4\iint vKv^\vartheta=C+E$，由 C2 有 $E\ge0$，要证 $E=0$。

取 $\delta_1$ 小，$\delta_{i+1}\le\delta_i^4$，$l_i=\sqrt{\delta_i}$，$a_i=\log(l_i/\delta_i)$。$B^i_z$ 是中心 $z$、横截面边长 $\delta_i$、纵长 $l_i$ 的开柱，$b^i_z=\delta_i^{-2}\mathbf1_{B^i_z}$，
$$
 t^i_z(L)=\frac{L(b^i_z)}{2\alpha a_i},\qquad
 T_i[f](L,x)=\frac1{l_i}\int b^i_z(x)f(t^i_z(L))\,dz .
$$
$b^i_z(x)dz/l_i$ 是概率，所以 $|T_i[f]|^r\le T_i[|f|^r]$。

### 荷

给定 $\mathbb R^3$ 中有限个点，两两距离互异。对 $s>0$，把距离不超过 $s$ 的点相连，连通分支称为尺度 $s$ 的**簇**。

**引理一。** $N\ge3$ 时，对任意 $p\ne0$ 可给各点配 $\mathbb Z/N$ 的荷 $c_i$，总和为 $p$，并且每个尺度的每个簇的荷和都不为零。

证明对点数归纳。最后一次合并把全体分成两簇。取 $p=p'+p''$，$p',p''\ne0$，因 $N\ge3$ 可行，再分别在两簇中配荷。更小尺度的簇都落在其中一簇内。

$c$ 只取有限多值，可取成位置的可测函数。三种颜色已够：$D_p=\sum_{a\le3}e^{2\pi\mathrm ipa/3}(s^a)^2/b_R$ 无迹。

### 边数与树

**引理二。** 设 $m$ 个点上有一张多重图 $\Gamma$，各点度数至多二，每个簇 $A$ 的内部边数 $e(A)\le|A|-1$。则对其最小生成树 $\mathcal T$ 有
$$
 \prod_{e\in\Gamma}\frac1{|e|}\le\prod_{\tau\in\mathcal T}\frac1{|\tau|}
$$
（直径不超过一）。若某个簇 $A$ 严格，它在尺度 $s_0$ 形成、在尺度 $s_1$ 并入更大的簇（$A$ 是全体时取 $s_1=1$），则右边可再乘 $s_0/s_1$。

证明：$\log|e|^{-1}=\int_{|e|}^1ds/s$。尺度 $s$ 有 $\kappa(s)$ 个簇，长度不超过 $s$ 的边都在簇内，故其条数至多 $m-\kappa(s)$，而 $\mathcal T$ 中恰有 $m-\kappa(s)$ 条。$s\in[s_0,s_1)$ 时严格少一条。

**引理三。** 若 $\Gamma$ 由圈和至多一条开链组成，每个簇都取等，则每个簇在 $\Gamma$ 中是一条连续的段。

证明按合并次序。两子簇各是一段，父簇取等时其间恰有一条边。段的内点度数已满，故这条边接在两段的端点上。

### 胖标记

对 $S\subset\{1,\dots,k\}$ 和 $e_i\ge1$（$i\in S$），给中心 $x$ 配 $\sum_Se_i$ 枚叶子，
$$
 A_e=\int v(x)\,dx\prod_{i\in S}\Bigl[\int\frac{b^i_{z_i}(x)\,dz_i}{l_i}
        \prod_{j\le e_i}\frac{b^i_{z_i}(x_{ij})\,dx_{ij}}{2\alpha a_i}\Bigr]
        \,D_{c}(x)\prod_{i,j}D_{c_{ij}}(x_{ij}),
$$
荷由引理一对全部 $1+\sum e_i$ 个点一次配好，总和 $p$。$A_e$ 是真实自旋的多项式。$Q_p(v)$ 是同色的磁 Wick 平方窗。

**引理四（胖标记）。** 送 $R\to\infty$ 后，$a_1\to\infty$ 时
$$
 \langle A_e\,\overline{\vartheta A_{e'}}\rangle
     =\Lambda\Bigl(\prod_{i\in S}T_i[t^{e_i}],\prod_{i\in S'}T_i[t^{e'_i}]\Bigr)+O(1/a_1),\qquad
 \langle A_e\,\overline{\vartheta Q_p(v)}\rangle
     =\prod_{i\in S}(e_i+1)!\;C+o(1).
$$
颜色归一到 $\Lambda(1,1)=\langle D_p(v)\overline{\vartheta D_p(v)}\rangle$。注意 $(e+1)!=\int_0^\infty t^e\,te^{-t}dt$。

证明第一式。按颜色积分，左边是把全部标记分到不同圈的和，每组荷和为零。一侧的叶子全在同一枚圈时，字符之积是 $\chi_p$，不论循环次序，对叶子积分恰给 $\prod T_i[t^{e_i}]$。两侧各自的总荷不为零，故两侧同圈。这是右边。其余分法由第三节的逐图上界，以各组循环次序的牛顿边积控制，常数只依赖标记数。跨侧的边有界。对一侧的点，每个簇的荷和不为零，故不是整圈之并，$e(A)\le|A|-1$。叶子不全在一枚圈上，由引理三必有严格的簇。用引理二，再把 $\mathcal T$ 放大为所有有标号树之和。每棵树以 $x$ 为根从叶往根积分，
$$
 \sup_X\int\frac{b^i_z(y)\,dy}{|y-X|}\le2a_i+C,\qquad
 \sup_{X,\,s}\int_{s\le|y-X|\le2s}\frac{b^i_z(y)\,dy}{|y-X|}\le C .
$$
前一式使全部积分有界。后一式使因子 $s_0/s_1$ 给出 $O(1/a_1)$，因为 $s_0,s_1$ 是两条树边的长度，或 $s_1=1$ 而 $s_0\le Cl_1$。

第二式用 C2。对侧的 $Q_p$ 给一条开链的两端，未上链的标记仍分到闭圈。与上面相同，只剩全体叶子在开链上成一段、且每个簇各成一段的项。因 $l_{i+1}\le\delta_i^2$，除去 $O(1/a_i)$ 的部分以后，$x$ 与尺度大于 $i$ 的叶子对尺度 $i$ 的柱如同一点，故经过次序共 $\prod(e_i+1)!$ 种。每种的内部积分是核 $G(X-y)b^i_z(y)dy/(2a_i)$ 的迭代。总质量至多 $1+C/a_i$；$X$ 离柱端至少 $\epsilon l_i$ 时至少 $1-C_\epsilon/a_i$；纵移超过 $\epsilon l_i$ 的质量至多 $C_\epsilon/a_i$。先送 $a_1\to\infty$ 再送 $\epsilon\to0$，极限为一，两条外接边可改回 $x$。

尺度分离只用在第二式，它就是大数律。不需要逐层取极限，也不需要对已得的权归纳。

### 倒数权的一致逼近

**引理五。** 给定 $\kappa,B,\epsilon>0$ 和偶数 $r$，存在多项式 $P$ 和 $J$，使 $[0,\infty)$ 上任一满足 $\int t^pd\sigma\le B^{p+1}(p!)^2$（$p\le J$）的测度 $\sigma$ 都有 $\int|P(t)-\frac1{t+\kappa}|^rd\sigma\le\epsilon$。

证明。对 $\xi\in\mathbb R$、$c>0$ 考虑 $w\mapsto\exp(\mathrm ix\frac{2c}{\pi}\log\frac{1+w}{1-w})$，它在单位盘全纯，模至多 $e^{c|x|}$，在 $w=\tanh(\pi\xi/4c)$ 取值 $e^{\mathrm ix\xi}$，第 $n$ 个 Taylor 系数是 $x$ 的 $n$ 次多项式。Cauchy 估计给出多项式 $Q$ 使 $|Q(x)-\cos\xi x|\le\eta e^{c|x|}$ 对所有复 $x=\sqrt t$，$t\ge0$ 及 $t=-\kappa$ 成立（后一点直接看收敛）。取偶部，$Q=q(t)$，$q(-\kappa)$ 任意接近 $\cosh(\xi\sqrt\kappa)$，可任意大。令 $P(t)=\bigl(1-q(t)/q(-\kappa)\bigr)/(t+\kappa)$，则 $|P-\frac1{t+\kappa}|\le|q(t)|/(\kappa|q(-\kappa)|)$。$rc$ 小时右边的 $r$ 次积分由矩界控制；$q$ 是多项式，只用有限阶矩。

$P$ 与尺度无关，所以不取柱宽的弱极限，也不取凸组合。$te^{-t}dt$ 也满足引理的条件。

### 阶乘增长

**引理六。** $\limsup_R\int T_i[t^p]\,d\Lambda\le B^{p+1}(p!)^2$，$B$ 与 $i,p$ 无关。

此段单独取题源 `405f1a36` 的[单圈柱矩 (8)](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/405f1a362f493dcb05c03aadbcff82ee1097ef49/research/ising-to-o-n/work/non-gaussianity/nullcone/weight.md#单圈的柱矩)及[逐图估计 (3)–(9)](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/405f1a362f493dcb05c03aadbcff82ee1097ef49/research/ising-to-o-n/work/non-gaussianity/nullcone/diagram.md#实根的平方和)。保持柱宽、$p$ 和辅助腿数 $d$ 固定，在互异位置先取格距极限，再送 $d\to\infty$。同向的 $d$ 枚可选磁腿取变量 $-\mathrm i z/d$。匹配递推给出添一枚编号的比值及其变化量，从而 $(c_1/c_0)^2-2c_2/c_0=O(nm)$。用 $2l+1$ 点插值回到零，每种有向循环次序的密度至多是其牛顿边积的 $C^{p+1}p!$ 倍。积掉对侧一枚，再从叶端积链，最后合计 $(p+1)!$ 种次序。已经固定出入腿编号，无须再逐点计交换。

Lean 的逐序结果为 [`Duration.cell_factorial`](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/Decay/Duration/Diagram/Result.lean)，已经核对声明与标准公理。其输入有 `Chain.IsFree`、`Low`、`Chain.Pinch` 和 `Chain.Positive`，输出为有共同常数 $C$ 的 $H(p+2)\le C^{p+1}p!$，对指定置换的格胞质量成立。[`Selector.Fat.growth`](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/Decay/Selector/Fat/Moment.lean) 对满足圈律条件的 `Soup` 使用这一估计，得到引理六的 $B^{p+1}(p!)^2$。

### 组装

取 $g_\kappa(t)=1/(t+\kappa)$，$c_\kappa=\int g_\kappa te^{-t}dt\uparrow1$，$\bar q=\frac1k\sum_iT_i[g_\kappa]\in[0,1/\kappa]$。

1. **上界。** $tg_\kappa(t)\le\mathbf1_{\{t>0\}}$，故根闭迹的命中上界和柱容量 $h_{B_z}(y)\le(1+o(1))\frac l{2a}G(y-z)^2$ 给 $\int\bar q\,d\Lambda\le C+o(1)$。
2. **下界。** 设 $h$ 是多项式。用引理五的 $P$，取
$$
 H=\sum_mh_m\frac{(k-m)!}{k!}\sum_{i_1,\dots,i_m\text{ 互异}}\;\prod_jT_{i_j}[P].
$$
它是引理四的权的线性组合，磁投影系数为 $h(c_P)$，$c_P=\int Pte^{-t}dt$。对相应的 $A$ 和 $Q_p$ 用反射 Cauchy 得 $\Lambda(H,H)\ge h(c_P)^2C-o(1)$。由引理六和 Hölder，$H$ 与 $h(\bar q)$ 在 $L^2(\Lambda)$ 中相差 $O_h(1/k)+o_P(1)$。所以 $\Lambda(h(\bar q),h(\bar q))\ge h(c_\kappa)^2C-o(1)$，再由 Weierstrass 对 $[0,1/\kappa]$ 上的连续函数成立。
3. **集中。** 取 $h$ 为 $c_\kappa$ 处高一、宽 $\eta$ 的帽，得 $\Lambda(|\bar q-c_\kappa|\le\eta)\ge C-o(1)$。
4. **余部。** 记该集合为 $A$。由 1、3，$\int_{A^c}\bar q\,d\Lambda\le C-(c_\kappa-\eta)C+o(1)$。由 Jensen，$1/\bar q\le\frac1k\sum T_i[t+\kappa]$，其积分至多 $B'$，与 $\kappa,k$ 无关。Cauchy 给 $\Lambda(A^c)^2\le B'\int_{A^c}\bar q\,d\Lambda$，又 $\Lambda(A)\le(C+o(1))/(c_\kappa-\eta)$。先送 $a_1\to\infty$、$k\to\infty$，再送 $\eta,\kappa\to0$，得 $C+E\le C$。

于是 $\iint v(K-2\alpha^2G^2)v^\vartheta=0$。被积函数非负，$v$ 任意，故 $K=2\alpha^2G^2$ 于一切非零位置，$K(e_1)=1$ 给 $\alpha=1/\sqrt2$。每个子列极限如此，所以沿全部半径成立。

### 分块

| 部分 | 内容 | 行数 |
| --- | --- | --- |
| 分析 | 引理五，组装 3、4 | 500–800 |
| 柱 | 引理一至三，树积分，链常数 | 900–1500 |
| 容量 | 柱的试函数，`tube.md` (6) | 300–500 |
| 命中 | `hit.md` (1)，用 `real-wick.md` (1) 和第六节第 1 条 | 1200–1800 |
| 圈 | 分圈公式，由第二节第 5 条的多桥测度取同点两端得到 | 800–1300 |
| 密度 | 引理六和固定标记数的多圈版本，`diagram.md` (1) | 1700–2400 |
| 组装 | 引理四，组装 1、2 | 900–1400 |
| 输出 | `Steady`、`Smooth`、`Replace`，`drift.md` (3) | 700–1100 |

**需要的输入。** 引理四第二式和密度界要用颜色平面不同的 C2：三色对角张量 $\operatorname{diag}(1,\omega,\omega^2)$ 不在单个平面内。Chain 计划在 `Decay/Chain/Colour/` 给出支撑互不相交的窗版本，尚未开始。引理四的叶子可互相靠近，须先用密度界去掉近对，再用窗版本。

引理五有更短的证明，可代替上面的共形映射：对 $\xi$ 分步延拓，每步 $|h|<c$，用 $|e^{\mathrm iy}-T_M(y)|\le|y|^M/M!$ 和权 $\sum_{p\le J}(cx)^{2p}/(2p)!$。须写明 $r\ge1$，并对所有 $1\le s\le r$ 取同一个 $P$。

## 六、两尺度比较（Far）

**需证** 11100–16800 行。$r=2^i$，$s=2^j$，$W_w=V(0,w)/\sqrt{g_r}$。

1. **强预测。** 盒预测的内积是容量内积，$P_rX_w/W_w$ 在 $L^2$ 中趋于容量预测。来源 `NG/steep/capacity.md` (1)，`NG/arrival/flux.md` (1)。只用二点。3100–5100 行。
2. **输出 F1：** 对每个 $\eta>0$ 存在 $j_0$，使 $j_0\le i\le j$ 时 $u_j\le(1+\eta)u_i$。取外窗 $w$、内窗 $f$ 和 $T_x(w,f)=\langle z_x^2\bar z_w\bar z_f\rangle/(2V(x,w)V(x,f))$。由 $S_x\ge0$ 的半正定，$2T_x(w,f)\ge T_x(w,w)+T_x(f,f)$，左边平均趋于 $u_i$，右边是 $u_j+u_i$（改写）。600–900 行。
3. **双远腿。** $r\to\infty$、$s/r\to\infty$、$u_j/u_i\to\theta$ 时，对内尺度光滑窗 $f,g$ 和外尺度光滑非负窗 $w,w'$，$\langle z_fz_g\bar z_w\bar z_{w'}\rangle/(2W_wW_{w'})\to\theta\int f\int g$。来源 `NG/arrival/{project,square,cluster,together,ratio}.md`。`Predict.abs_pairing_sub_overlap_le`、`overlap_mem`、`Predict/Bound.covariance_le` **已有**（一般 $N$）。6800–9800 行。
   按[亏损切段](#按亏损切段)时只需 $\theta=1$，由 `square.md` 的 Cauchy 估计得到，不需要 `ratio.md` 及其共同平移不变性。第 2、4 条也不再需要，换成输出 R。
4. **输出 F2：** 存在 $c_0>0$、$j_0$，使 $j_0\le a<b$ 且 $u_b\le u_a/2$ 时，对内尺度的一个固定光滑形状概率 $p_a$，支在 $Q_{2^a/1000}$，有 $S_{p_a}(w_b-w_a,w_b-w_a)+V(p_a,w_b-w_a)^2\ge c_0$。$w_j=-\Delta_{\rm lat}[\chi(\cdot/2^j)]$。来源 `NG/summable/loss.md` (3)。600–1000 行。

## 七、体积窗亏损绝对可和（Volume）

**需证** 7300–11200 行。不用 (H)，也不用第三至六节，可以先做。

1. **格点谱锥** $E\ge c|p|_\infty$，`ward/flux/cone.md` (1)。800–1500 行。
2. **输出 V1：** $\sum_j2^{5j}(\Delta^2V)(2^je_1)<\infty$，及离开原点的界。`NG/summable/laplacian.md` (1)。2500–3500 行。
3. **输出 V2：** 固定光滑非负紧支 $\varphi$，$R=2^j$，$f=R^{-5/2}\varphi(\cdot/R)$，则 $\sum_jD_j<\infty$，$D_j=\langle X_f^2\rangle^2-\tfrac13\langle X_f^4\rangle$。发散时得到非零的 $-2$ 次齐次四点分布，两次 Laplace 后支在对角，再证它为零。来源 `NG/summable/{average,expose,double,star,window}.md`。4000–6200 行。宜用测试函数上的多线性型，不用流形上的分布。

## 八、同一切口的三角求和（Triangle）

**需证** 7400–11300 行。依赖第二、七节，不用 (H)。来源 `NG/summable/triangle.md` (1)。

**输出 T：** 存在 $\mu_j\ge0$，$\sum\mu_j<\infty$，$C,j_0$，使任意 $j_0\le a<b$ 和支在 $Q_{2^a/1000}$ 的概率 $p$ 有
$$
 S_p(w_b-w_a,w_b-w_a)+V(p,w_b-w_a)^2\le C\,m\log\Bigl(2+b-a+\frac1m\Bigr),\qquad m=\sum_{j=a}^{b-1}\mu_j .
$$

1. **单步。** $S_p(X_j,X_j)+V(p,X_j)^2\le C\mu_j$，$X_j=w_{j+1}-w_j$。`NG/arrival/side.md` (5)、`NG/plateau/{seamfield,edgeplane,spread}.md`。2500–3800 行。
2. **通量。** 横向零动量的正矩阵对半径单调，`NG/reconnect/{prefix,flux}.md`。1300–2000 行。
3. **全方向反射。** `NG/arrival/hilbert.md` (1)，引用 `triple`、`front`、`planar`、`turn`、`maximum` 各一小段。2500–3900 行。
4. **上三角引理。** 每个切口的平方和至多 $B^2$，则 $\|T\|\le CB\sqrt{\log(2+n)}$，连同 Gram–Schmidt 组装。1100–1600 行。引理和切口分拆已逐步核对。

## 九、四荷接触（Contact）

**需证** 9300–14600 行。依赖第二节，其余独立，不用 (H)。来源 `NG/summable/contact.md` (1)。

**输出 K：** 对每个 $c,C>0$ 存在 $C'$，使 $R\ge2$、$0\le f\le CR^{-5/2}$、$\operatorname{supp}f\subset Q_{CR}$、$B\subset\{f\ge cR^{-5/2}\}$ 时
$$
 \Bigl(\frac1{24R}\sum_{i\in B}\langle z_i^4\bar z_f^4\rangle\Bigr)^2\le C'\sqrt{\log(2R)}\,\bigl(\langle X_f^2\rangle^2-\tfrac13\langle X_f^4\rangle\bigr).
$$

1. **中心标记。** `NG/plateau/score.md` (1) 的后两行与 (4)。1300–1900 行。
2. **两点消去。** `NG/paint/contact.md`，一条桥的情形，用 $N\ge3$。1000–1600 行。
3. **带场的二点与三种质量。** `NG/plateau/row.md` (1)(2)，`NG/plateau/tilted.md` (1)(2)(3)(5)。2700–4000 行。
4. **亲和度。** $\int(\sqrt{R_t}-1)^2d\Pi_1\le\tfrac12t^2D$，`NG/plateau/affinity.md` (2)，用 `dimer-hit/color-wick.md` (4)(7) 和槽数极限。`Stiffness/Predict` 的同类有限下降只有一份外场，可借结构。3500–5700 行。
5. **合并。** 取 $t^2/2=\sqrt{\log2R}$。850–1400 行。

## 十、反向跨越（Backward）

**需证** 6300–9000 行。依赖第二至六节。来源 `NG/reconnect/backward.md` (2)(3)，只做 $s/r\to\infty$ 一支。

**输出 B：** 存在 $\delta>0$、$M,j_0$、$C$，使 $j_0\le i$、$i+M\le j$、$|u_j/u_i-1|\le\delta$ 时 $m(j)\ge m(i)/C$。

1. **固定阶矩。** 把双远端的有界读数传回矩，`NG/arrival/mixed.md` (2)–(4) 与 `NG/insert/phase.md`。3500–5000 行。
2. **平均双标记。** $\sum_i\pi_i\bigl|M(Pz_i^2)/(c_r\,M(P))-1\bigr|\to0$，对 $k$ 固定的正标记表 $P$ 一致，$\pi$ 是内尺度光滑概率，单位见 `NG/replica/reserve.md` (1)。900–1300 行。
3. **交错。** `NG/positive/orbit.md` (1) 与 `NG/reconnect/relation.md` (2)。600–900 行。
4. **删点。** 逐阶积分第一条臂的时间，删去过长的点，再用第二节第 4 条。1300–1800 行。

与 `vanish.md` 自己的跨越相比，后者也要第 1、2 条，另需 5400–8000 行，而本节第 3、4 条只有约 2000–2700 行。

## 十一、合并（Combine）

**已证**，两版的前提见下。第一部分是纯实数列，下面的陈述是 `Combine.false_of_crossing`，最终定理是 `Combine.axial_decay`。

```lean
theorem false_of_crossing {u m D μ : ℕ → ℝ} (hu : ∀ j, 0 < u j ∧ u j ≤ 1) (hm : ∀ j, 0 < m j)
    (adjacent : Tendsto (fun j => u (j+1) / u j) atTop (𝓝 1))
    (upper : ∀ η > 0, ∃ j₀, ∀ i ≥ j₀, ∀ j ≥ i, u j ≤ (1+η) * u i)
    (hμ : ∀ j, 0 ≤ μ j) (sμ : Summable μ)
    (halving : ∃ c > 0, ∃ j₀, ∀ a ≥ j₀, ∀ b > a, u b ≤ u a / 2 →
      c ≤ Real.log (2+(b-a:ℕ)) * ∑ j ∈ Finset.Ico a b, μ j)
    (cross : ∃ δ > 0, ∃ M j₀ : ℕ, ∃ C > 0, ∀ i ≥ j₀, ∀ j ≥ i+M,
      |u j / u i - 1| ≤ δ → m i ≤ C * m j)
    (hD : ∀ j, 0 ≤ D j) (sD : Summable D)
    (contact : ∃ C, ∀ j ≥ 1, m j ^ 2 ≤ C * Real.sqrt j * D j) : False
```

1. 取 $\eta\le\delta/10$，从大的 $t_0$ 起，$t_{k+1}$ 为首个 $j>t_k$ 使 $u_j\le(1-\eta)u_{t_k}$。`adjacent` 给 $u_{t_{k+1}}\ge(1-2\eta)u_{t_k}$ 和 $t_{k+1}-t_k\to\infty$。`upper` 给段内 $u_j\le(1+\eta)u_{t_k}$。
2. `cross` 每段只付一次 $C$。距段首不足 $M$ 的目标从上一段首出发。所以 $t_k\le j<t_{k+1}$ 时 $m(j)\ge c\,C^{-k}$。若只有有限次下降，$m$ 有正下界，第 4 步更直接。
3. 取 $q$ 使 $(1-\eta)^q\le\tfrac12$。各段 $[t_{ql},t_{q(l+1)})$ 不交，`halving` 给 $\sum_l1/\log(2+t_{q(l+1)})<\infty$。各项递减，故 $k=o(\log t_k)$。
4. 于是 $m(j)\ge j^{-1/8}$ 于充分大的 $j$，而 `contact` 给 $\sum m(j)^2/\sqrt j<\infty$，矛盾。

### 按亏损切段

可以在亏损首次超过常数处切段，不在 $u$ 首次下降处切。采用这一版，上面的一版保留。记
$$
 q_p(i,j)=S_p(w_j-w_i,w_j-w_i)+V(p,w_j-w_i)^2 ,
$$
$p$ 取遍支在 $Q_{2^i/1000}$ 的格点概率，$i$ 总是段首。若对一切 $i\le l\le j$ 和这样的 $p$ 都有 $q_p(i,l)\le\kappa$，称 $[i,j]$ 为 $\kappa$-静止（`Combine.Still`）。

1. **费用。** T 对 $p$ 一致，所以非静止段满足 $c\le\log(2+n)\sum\mu$，$n$ 为段长。短段由单步界 `Ratio.Single` 排除。
2. **延长。** $q_p^{1/2}$ 是半范数，单步费用趋零，所以 $\kappa/2$-静止的充分晚的段再延长固定 $M$ 步仍为 $\kappa$-静止。距段首不足 $M$ 的目标仍从上一段首出发。
3. **计数。** 从充分晚的 $a$ 起，尺度 $j$ 以前的段数至多 $c^{-1}\log(2+j)\sum_{l\ge a}\mu_l$。系数可取任意小，故仍有 $m(j)\ge j^{-1/8}$。

需要的输出是 T、单步界、V2（三项已证）、K 和 **B′**：存在 $\kappa,M,j_0,C$，使 $j_0\le i$、$i+M\le j$、$[i,j]$ 为 $\kappa$-静止时 $m(i)\le C\,m(j)$（`Combine.Onward`）。F1、F2 和 S 的相邻比都不再进入合并。上述步骤已证：实数列 `Combine.false_of_segment`，最终定理 `Combine.axial_decay_direct`。

B′ 由输出 R 和 `Combine.Inward` 得到（`Combine.onward_of_constant`，已证）。`Inward` 是第十节的输出 B 再多给一条前提：$[i,j]$ 为 $\kappa$-静止。它弱于 B，证明时静止性和 $u_j/u_i\to1$ 都可用。至此只剩 K、`Inward` 和 R 三项（`Combine.Direct.of_constant`）。

**输出 R（`Combine.Constant`，未证）：** 对每个 $\delta>0$ 存在 $\kappa,M,j_0$，使 $j_0\le i$、$i+M\le j$、$[i,j]$ 为 $\kappa$-静止时 $|u_j/u_i-1|\le\delta$。论证如下，未逐行复核来源。取失败列，$r=2^i\to\infty$，$s/r=2^{j-i}\to\infty$，$\kappa\to0$。

1. 对固定光滑形状的 $p$，$S_p(w_i,w_i)\to0$ 由 P2。三角不等式给 $S_p(w_j,w_j)\to0$，即 $\tfrac12\langle z_p^2\bar z_{w_j}^2\rangle/V(p,w_j)^2\to1$。
2. 小对角公式 `NG/arrival/cluster.md` (3) 对任意非负外权成立，不要求两外点互离，也不要求 $u_j/u_i\to1$，只用 $b_s/g_s\lesssim b_r/g_r$（`NG/twoplane/regular.md` (1)）。把 $w_j$ 写成两枚非负窗之差，按双线性用四次。右端取 $p=\eta_{\epsilon,x}$，先送尺度再送 $\epsilon$，由第 1 条得 $\alpha\int v$。
3. 左端是 $\tfrac12\langle z_x^2\bar z_{w_j}^2\rangle$ 对 $|x|=O(r)$ 的平均，由外尺度的光滑读数 `Ratio.Smooth`（$k=0$）得 $\alpha(u_j/u_i)\int v$。所以 $u_j/u_i\to1$，矛盾。

得到 $u_j/u_i\to1$ 以后，第十节所需的双远腿就是 `NG/arrival/square.md` (2) 的原假设，不经过 `ratio.md`。

**`Quadratic → Comparable` 不是可以单独证明的一步。** `NG/summable/charge.md` (1) 对每个边界态给 $Rb_R\to0$，而 (H) 下 $Rg_R$ 有正下界，所以反设下必有 $u_j\to0$，`Combine.Comparable` 不成立；证明它就等于直接证明 (H) 不成立（与 `Combine.not_comparable` 合起来）。其余已考虑的估计只控制 $u$ 的相对变化（平方可和）或给 $u$ 的上界，都给不出正下界。

**`Backward.Pairs` 的归约（已证）。** 由 Rayleigh 的斜率单调，对每个外窗有 $M_w(y^2y'^2)\le M_w(y^2)M_w(y'^2)$（`Backward.Double.pair_le`）。所以只需在光滑源 $p_m$ 加权下平均成立 $\bigl(\sum p_m(y)M_w(y^2)\bigr)^2-\sum p_m(y)p_m(y')M_w(y^2y'^2)\le\varepsilon u_m^2$（`Backward.Double.Average`），坏对的个数由此和 $M_w(y^2)\ge\theta u_m$ 控制（`pairs_of_average`、`inward_of_average`）。平均下界按 `NG/replica/reserve.md`「从头三项到全部远腿」的实根论证，只需三项系数。

**二远腿（已证）。** `Far.Mixed.second` 在同一份 `Far.Selected` 下给出 `NG/arrival/mixed.md` 的下界 $\liminf\langle D^2\bar z_U^2\bar z_W^2\rangle/(4u_m^2)\ge6$，$D=\sum p_m(y)z_y^2$。两次奇切口控制有界三角试验，截断参数先于平滑宽度选定。光滑侧由四个实根的互补乘积给出因子六。`tested_close` 用强预测和无迹替换比较两侧的有界读数，`second_of_tested` 完成合并。这里不需要四远腿的 $L^4$ 条件矩界。

### 接口的来源

`adjacent` 是 S，`upper` 是 F1，`halving` 是 F2 加 T（$c_0\le Cm\log(2+n+1/m)$ 推出 $m\ge c/\log(2+n)$），`cross` 是 B，$D$ 是 V2。`contact` 由 K 得到：取 $\varphi$ 在足够大的盒上不小于一，$B$ 为正比例小盒，则 $f\ge cR^{-1/2}\tau_ih$ 对一切 $i\in B$、$h\in\mathcal H_R$ 成立，$|B|\asymp R^3$。

最后由 $X_n/n^2\to0$ 和 `spinTwoPoint_decay`（**已有**，一般 $N$）得到每根轴的 $o(1/R)$。证明与 `Stiffness.axial_decay` 相同，后者只写了 $N=2$，应抽出一般引理。

## 拆分

| 模块 | 输出 | 依赖 | 行数 |
| --- | --- | --- | --- |
| Frame, Combine | P1–P3，最终定理 | 各节输出 | 1500–2300 |
| Graph | 第二节 | 无 | 5300–8400 |
| Leg | 第三节 | Graph 第 1 条 | 5600–8900 |
| Chain | C1，C2 | Frame，Graph，Leg | 10700–16800 |
| Selector | S | Chain，Graph 第 5 条，Far 第 1 条 | 7000–10000 |
| Far | F1，F2，双远腿 | Selector，Volume 第 1 条 | 11100–16800 |
| Volume | V1，V2 | Graph 第 1、2 条 | 7300–11200 |
| Triangle | T | Graph，Volume | 7400–11300 |
| Contact | K | Graph | 9300–14600 |
| Backward | B | Far，Leg，Graph | 6300–9000 |

关键路径是 Graph、Leg、Chain、Selector、Far、Backward、Combine，约 5.3–7.9 万行。Volume、Triangle、Contact 可以并行，在 Combine 才汇合。Combine 的实数列引理和 Frame 可立即动手。

## 原稿的缺口与隐藏假设

* **分量数。** `NG/arrival/ratio.md` 沿用的 `NG/saturation/dust/{metric,point,plateau}.md` 写明 $N=3,4$，一般 $N$ 只由 `NG/arrival/hard.md` 一句话转引。第六节第 2 条绕开了它们。
* **W。** `tensor`、`selector`、`square`、`reserve`、`backward` 都以 W 为前提。(H) 下它由 P2 供给，形式化时应把 P2 写成接口，不写成假设。
* **C2 的第三步。** 多点的 `star` 不等式要把磁源放在张量附近，两者没有分面，收敛须改由平滑张量的 $L^p$ 界得到。原稿没有这一段。退路是 `NG/tensor/edge.md` (2) 加 `color.md` (5)，多 800–1500 行。
* **嵌套尺度。** `prism.md` 只处理一个尺度。第五节的“胖标记”引理是新的，陈述和证明已写全，未经第二人复核。它依赖颜色平面不同的 C2。
* **双远腿的平移不变。** 只有按 $u$ 切段时才需要。`ratio.md` 对两外点分居内区两侧的情形写得很简，`square.md` (5) 的锥管论证只写“逐字适用”，都要重写。带号窗要求所有正窗对得到同一个 $\theta$，只证上界不够。
* **固定阶矩的推广。** `reserve.md` (2) 对一般无迹矩阵和复延拓只有口头说明，等于重做一遍 `mixed.md`。
* **谱锥。** `ward/flux/cone.md` 开头只写 XY 或 Ising。证明依赖的 `chart.md` 看来只用反射正性、平移和 `Prediction.estimate` 型的界，一般 $N$ 应成立，未逐行核对。Lean 的 `Law.light_cone` 是连续极限版，不能代用。
* **转引证明而非结论。** `hilbert.md` (2) 借用 `front.md` 的证明，后者的窗有额外间隙，须重写。`score.md` 的比根论证没有处理重根和零多项式。

没有发现循环引用。没有一步被确认为错误，但上面第三、四条是真正需要先补数学的地方。

# 快纪录的四阶亏损

**已证。** [Deficit.has_deficit](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/Decay/Deficit/Result.lean)（`8be42da8`）给出[严格幂次](decay-strict.md)第九节的全部输入。假设是 `Setting β ν i j`，即 $N=3,4$、`Threshold.BoundaryState β ν` 和 $i\ne j$。取好 $\eta$ 后，每个纪录常数都可选自己的窗和正下界。下文保留最初的依赖调查，阅读估计、候选接口和原稿待核项不代表 Lean 余项。

* `mirror_moment`、`Fine.Past.fine_point`、`Fine.Thin.fine_layer` 经 `Subspace.result` 及 `Terminal.translation` 接到 `Terminal.result`。
* `Terminal.cap_input` 给出同一试验在各子阶上的静态界。`Terminal.terminal_start` 通过长度为零的报告段给出初始界。
* `Joint.column` 将筛选和共同门槛的估计代入 `Joint.Finish.column_change`。`column_change` 和 `has_deficit_of_change` 完成两列响应与四阶亏损的接合。

数学依据是题源 `4730c9d` 的 `non-gaussianity/positive/active.md`。下文页名相对 `non-gaussianity/`，`P/` 表示 `positive/`。行数是阅读估计，没有试写。

## 结论

* 可拆成十二个模块，各不超过一万行，合计约 **4.9–8.2 万行**，低于原先的 11–18 万行。
* 差额来自三处：删去链上没有真正引用的页；去掉开关先验（见「磁源」）；只保留每条陈述实际用到的情形。
* 没有发现循环引用，也没有找到确定的数学缺口。有七处原文只写了梗概或只作断言，列在「不完整之处」。各页本身都标「待复核」，本次没有逐行复核。
* 只弱化为「不存在 $R_n\to\infty$ 使亏损趋零」不能缩短主体。次数 $L\le j\le J=R^{1/(A+1)}$ 无界，固定倍率上的 Wick 性、牛顿核和 $b_{MR}\ge(c/M)b_R$ 都用不上。主体只用纪录条件本身，三点下界只在磁源用一次。

## 与原页不同之处

1. **磁源直接用平方，不用开关。** 见模块一。先验就是 $\nu$，于是起点的 Appell 表均值为零，`slow/start.md` 的 (2)、`cascade/switch.md`、`discovery/tilt/bounded.md`、`spur/lock.md` 和开关密度的高矩都不再需要。
2. **窗在纪录常数之后选。** `Result.strict_of_deficit` 只对 $C=2^{1+\eta}$ 调用一次，`loss_of_deficit` 也逐 $C$ 使用。所以 `HasDeficit` 的量词取 $\exists\eta\,\forall C\,\exists\varphi$，省去 `discovery/front.md` 末段的缩放和 `spur/mixed.md` 的受控子窗。
3. **二值报告代替布朗运动。** 见模块二。概率空间是有限树，停时、最小支配范数和适应性都成为有限问题。
4. **提前停止只需概率 $o(1)$，** 不需 $n^{-20}$。
5. **终止处的权取 $\zeta_b$，** 删去 `slow/junction.md` 的 $H_s^\theta$ 版本。
6. **秩引理手算。** `P/rankgraph.md` (1) 的约四千个分割似可由次模性化为 $j=4$ 和一种 $j\ge5$ 的情形，不需枚举。只有草稿，动手时先核。
7. **不用的页。** `slow/{multiband,pool,soft,micro}`、`P/{cell,sample,frequency}` 全页；`slow/stitch` 除 (8)；`P/power` 除 (3)；`P/{orthogonal,remote}` 并入细格一节。

## 约定

$z=s^i+\mathrm is^j$，$b_R=$ `double`，$\rho=1+\eta$，$Y=R^3b_R^2$，$q_x=|z_x|^2-2/N$，$Q=q/\sqrt Y$。纪录指 `IsRecord b ρ C₀ R`。$K_r$ 是 $Q$ 的零场联合累积量，$V=\log\mathbb E_\nu e^{z\cdot Q}$，$\mathcal A(z)=e^{z\cdot Q-V(z)}$，$\mathcal A_r=\nabla^r\mathcal A(0)$。$\|\cdot\|_p$ 对矩阵是 Schatten 范数，张量按任一单槽对其余槽展开。$I$ 是第一坐标的二进区间，$w(I)$ 是归一宽度，下标 $I$ 表示指定的一槽限在 $I$。

测量薄层 $S=\{0<x_1\le Rn^{-a},|x_2|,|x_3|\le sR\}$，$a=1/2$。磁窗在 $x_1\le-cR$ 一侧。

**参数次序。** 每个箭头表示后者可依赖前者，全部只取存在量词：
$$
 \delta\to A\to h\to\kappa\to\gamma\to\eta\to C_0\to(\varphi,s)\to P_0\to n\to\tau\to R_0\to m .
$$
$L=\lceil n^\kappa\rceil$，$J=\lceil R^{1/(A+1)}\rceil$，$u=n^{-\gamma}$，$v_0=u/4$，$a_j=n^{-d_4}\sqrt{j!}\,u^j$。$n$ 是大常数，关于 $n$ 的估计对所有 $R\ge n$ 一致。$m$ 是每个单位时段的步数，在 $R$ 固定以后才取大。

每条接口的公共前提写作 `Setting`：`BoundaryState β ν`、$N=3,4$、$i\ne j$、$\rho=1+\eta$、$R\ge R_0$ 为纪录。

## 一、磁源（Source）

**3500–6500 行。** 来源 `discovery/front.md` (2)，`P/distant.md` (2)，`P/highpass.md` (2)，`P/branching.md` (3)–(5)，`../ward/flux/cone.md` (1)。

令 $T_1=|z_f|^2$，$T_2=-\sum_{k\ne i,j}(s^k_f)^2$，$X=s^i_f$，$\mathbb EX^2=1$。给定半径后两块条件独立，$T_1,T_2$ 的条件均值都随 $|z_x|$ 递增。

```lean
theorem source_cov : cov T₁ T₂ = 2*(N-2) * (1 - (∫ X^4)/3)
theorem source_amp (x) : cov T₁ (q x) = cov T₂ (q x)
theorem tilt_nonneg (w : Site → ℝ → ℝ) (hw : 有限多点非平凡, 正, 连续) :
  0 ≤ cov[w] T₁ T₂ ∧ 0 ≤ cov[w] T₁ (q x) ∧ 0 ≤ cov[w] T₂ (q x) ∧ 0 ≤ cov[w] (q x) (q y)
theorem source_lower (C₀) : ∃ φ, IsWindow φ ∧ Behind φ ∧ ∃ s c K R₀, ∀ R ≥ R₀, IsRecord b ρ C₀ R →
  ∀ x ∈ cube s R, c * b R ≤ cov T₁ (q x) ∧ cov T₁ (q x) ≤ K * b R
theorem amp_moment : ∃ C, ∀ p ≥ 2, ∀ v ≥ 0, ‖∑ v x * q x‖_p ≤ C*p*(∑∑ v x * v y * cov (q x) (q y))^(1/2)
theorem lattice_cone : ∃ C, ∀ a ∈ {e₂, e₃, e₂+e₃} 及立方像, |p| ≤ C*E 在转移与面内平移的联合谱上
theorem separated : 一枚插入与其余相距 ≥ b 且作 l 阶消矩平移, 则期望多得 (C*l*r/b)^(l/2)
```

* 前两式只用 $O(N)$ 对称：$\mathbb E|z|^2|z'|^2$ 与 $\mathbb EX^4$ 同为 $\mathbb E|s_f|^4$ 的倍数。已核。
* `source_lower` 的下界是 $\kappa_N\sum f_uf_vH_{uv}(x)$ 的同侧形式。由 `Growth.triple_lower` 的四盒把双荷限在最左，另需几百行。上界用 `Growth.table_separated`。
* `tilt_nonneg` 部分已有：`Radial.Associated`（任意单点正权，一般 $N$）、`AmplitudeFKG`、`AmplitudeCoupling`。尚缺两块的条件均值递增及到 $\nu$ 的极限。
* 格点谱锥没有现成的。`Decay/Energy/SpectralCone` 和 `Critical/Rotation/Cone` 都是连续参数。

## 二、报告（Report）

**2500–4000 行，与模型无关。** 来源 `discovery/tilt/clock.md` (2)，`P/change.md` (1)，`symmetric/adaptive.md` (1)，`active.md` (2)–(4)。

第 $k$ 步读位置 $x_k$，增益 $g_k\in[0,1/2]$ 由以前的报告决定，报告 $\xi=\pm1$ 的概率为 $(1\pm g_kq_{x_k})/2$。记 $c_F=\operatorname{Cov}_k(F,q_{x_k})$，$\bar q=\mathbb E_kq_{x_k}$。以下恒等式没有余项：
$$
 \mathbb E_{k+1}F-\mathbb E_kF=\frac{g_k\xi c_F}{1+g_k\xi\bar q},\qquad
 \mathbb E_k\operatorname{Cov}_{k+1}(F,G)=\operatorname{Cov}_k(F,G)-\frac{g_k^2c_Fc_G}{1-g_k^2\bar q^2}.
$$

```lean
theorem posterior : 后验 = ν.tilted (∏ k, (1 + g k * ξ k * q (x k)))     -- 单点权之积, 保持 tilt_nonneg
theorem budget (T₁ T₂) : E ∑ k, g k^2 * c₁ k * c₂ k ≤ cov T₁ T₂
theorem adjoint (hclock : g² 总时钟与 ∑_y Cov_k(q x, q y) 之积 ≤ u) : E|E_end F - E_start F|^2 ≤ 2*u*E(Var_start F)
theorem dual_mass : ∑ x, E|Cov_k(F, q x)| ≤ ‖F‖₂ * (∑∑ cov (q x) (q y))^(1/2)
theorem square_function (p ≥ 2) : Hilbert 值有限鞅的正反两向平方函数不等式, 常数只依赖 p
theorem exponential_tail : 增量有界的鞅的 Freedman 不等式
theorem keep_drift (G) : ∑ k, E^G |v k|^2 ≤ 2*log(1/P(G))     -- v k = E^G[ξ|·] - E[ξ|·]
```

* `dual_mass` 取符号 $x(\text{报告})\in[-1,1]$ 作对偶，再用协方差非负和上鞅性，不需时钟。收口处可用它代替 `active.md` (2)。
* `keep_drift` 是相对熵的链式法则加 Pinsker。
* 可复用 `FixedCenter/Moderate/Record/{Binary,Entropy,Posterior,Experiment}`（二值读数、两点次高斯、相对熵一步、后验均值）。它们的读数强度不随报告改变，适应的强度须新写。
* 时钟仍要，供模块八切短时段：$\lambda_x=\tau/(Yd_x)$，$d_x=1+Y^{-1}\sum_vv^{-\gamma}\sum_{|y_1-x_1|\le4vR}\operatorname{Cov}(q_x,q_y)$。原式中含两份开关的项可删。

## 三、矩阵（Schatten）

**4300–7600 行，与模型无关。** 来源 `P/dominance.md`，`P/creation.md`，`P/pinch.md` (1)，`slow/triangle.md` (1)，`slow/cap.md` (7)。全部在有限维、有限时刻证明，常数与维数和时刻数无关。

```lean
theorem triangle : ‖upper M‖_p ≤ C_p * ‖M‖_p          -- p = 4, 8 直接算, 2 < p < 8 插值
theorem matrix_square (p) : ‖‖M_end‖₄‖_{L^p} ≤ C_p * ‖(‖∑ E dM dMᵀ‖₂ + ‖∑ E dMᵀ dM‖₂)^(1/2)‖_{L^p}
theorem common_bound (H 自伴鞅) : ∃ C ≥ ±H_s ∀ s, ‖‖C‖_q‖_{L^p} ≤ C_p * ‖‖H_end‖_q‖_{L^p}       -- q = 7/2, 4
theorem prefix_bound : ±(Xᵀ J_s Z + Zᵀ J_s X) ≤ B ∀ s, ‖B‖₄ ≤ C * ‖X‖_op * ‖Z‖₄
theorem deduction (P_s 递减投影, D^t = P_t D^t P_t ≥ 0) :
  (∀ s, 0 ≤ P_s (H_s - D_s) P_s ∧ P_s H_s P_s ≤ P_s C P_s) → ‖D_end‖₄ ≤ C₀ * ‖C‖₄
theorem compensator (X_t ≥ 0) : ‖‖∑ E_t X_t‖_q‖_{L^p} ≤ C_p * ‖‖∑ X_t‖_q‖_{L^p}                     -- q = 7/2
theorem insert_other, insert_same, contract, insert_two                                           -- creation (2)–(5)
```

公开的 `SchattenNorm.lean`（实指数、三角不等式）可移植。三角截断、支配和平方函数没有现成的。

## 四、组合（Table）

**3900–6400 行，与模型无关。** 来源 `P/rankgraph.md` (1)–(3)，`P/branching.md` (3)，`P/polynomial.md` (2)、(6)，`slow/stitch.md` (8)，`slow/stratum.md` 的两列恒等式。

| 陈述 | 内容 | 行数 |
| --- | --- | --- |
| `rank_pair` | $b$ 个三维顶点，每点在九个方向各有一个伙伴约束，每对方向张成至多二维，则秩 $\ge(2+\epsilon_0)b$，$\epsilon_0>0$ | 400–700 |
| `position_sum` | $\alpha<1$ 时 $R^{-3N}\sum_x\exp(\alpha\int_1^Rr(w)\,dw/w)\le(C(1+\lvert\mathcal L\rvert))^{CN}$ | 350–600 |
| `layer_charge` | 各层退役数与合并数由秩积分支付，余量为固定比例 | 400–700 |
| `smoothing` | 支在 $[-s,s]^3$ 的偶位移权，保持低于 $K$ 次的多项式，范数至多 $CK^C$ | 300–500 |
| `polynomial_moment` | 由标量交叠的矩恢复 $\mathbb E[Z^{\otimes c}\otimes F]$ 的 HS 范数，指数 $0.28c+0.265f$ | 650–950 |
| `symmetric_power` | $\lVert\operatorname{Sym}(A^{\otimes l})\rVert_2\le C^lM^l(l!)^{-(r-1)/2}$，$r=2,3$，$\lVert A\rVert_{\rm op}\le Ml^{-100}$ | 300–450 |
| `partition_tensor` | 累积量分拆、Appell 表、三阶校正表的张量代数，$\mathcal A(z)\mathcal A(w)=\mathcal A(z+w)e^{V(z+w)-V(z)-V(w)}$，分拆项的范数相乘 | 1500–2500 |

最后一行是模块五至七、九至十二的公共语言，应最先定稿。

## 五、累积量（Cumulant）

逐层合并的完整论证见 [deficit-merge.md](deficit-merge.md)。

**4200–7300 行。** 依赖一、四。来源 `P/branching.md` (2)，`P/degreebound.md` (3)，`P/bulk.md`，`slow/fold.md` (5)、(6)，`slow/start.md` (3)–(5)。

```lean
theorem cumulant_box : ∑ x ∈ 盒 O(R), 第一坐标在宽 v*R 的层, |K r x|^2 ≤ (C*r)^(C*r) * v^(c*r) * min 1 (w(I)^c)   -- r ≥ 4
theorem low_schatten (b = 2, 3) : ‖|K b|_I‖₄ ≤ C * min (v^c) (w(I)^c) ∧ ‖K b‖_op ≤ C * v^(1/2+c)
theorem far_kernel : ‖K b 限到直径 z*R‖_op ≤ C*z^(e*b/2-ε) ∧ ‖同上‖₂ ≤ C*z^(e*b/2-3/2-ε)            -- e = 3-2ρ
theorem except_kernel (t 枚例外槽, N = R/W) : ‖K r‖₂ ≤ (C*r)^(C*r) * N^(-c*r+C*t) ∧ (t = 0 → ‖K 3‖_op ≤ C*N^(-1-c))
theorem start (P(G) ≥ 1 - exp(-L^β)) : (1 ≤ r → E 𝒜_r = 0) ∧ ‖(K^G b - K b)_I‖₂ ≤ exp(-L^β/4)*w(I)^δ
  ∧ ‖(E W_r W_rᵀ)_I‖₄^(1/2) ≤ v^(c*r) * w(I)^δ                                                      -- 1 ≤ r ≤ L
```

核心是 `branching.md` (2) 的逐层合并：每层把相邻插入合并或拆分，再对在某一方向孤立的一枚作消矩平移。先写成归纳树加势函数，次数的损失允许 $n^{Cd}$。

## 六、细格（Fine）

**5400–8900 行。** 依赖一、四、五。来源 `slow/fine.md`，`slow/stratum.md` (3)，`P/remote.md` (1)。

$\mathcal P$ 为一张真面及后方全部自旋，目标在前方，间隙 $g$，$Z_j=\mathbb E[\mathcal A_j\mid\mathcal P]$，$H_D$ 在 $D$ 中的槽上取边长 $d_i$ 格胞的高频部分。

```lean
theorem fine_coarse (r) : ‖‖H_D Z_j‖₂‖_{L^r} ≤ (C_r*j*R/g)^(C*j) * ∏ i ∈ D, (d i/R)^c
theorem fine_low (j ≤ 2) : ‖‖H_D Z_j‖₂‖_{L^2} ≤ C_ε * N^(C*(ε+η)) * ∏ i ∈ D, (d i/W)^c
theorem fine_single (p) : ‖‖H_D E[Q|𝒫]‖₂‖_{L^p} ≤ C_p * N^(C*η) * (d/W)^c
theorem fine_zero (j ≥ 2) : ‖H_D K j‖_op ≤ (C*j)^(C*j) * ∏ i ∈ D, (d i/R)^c
```

只留这四种情形，不证原页对 $j,n$ 同时一致的强式。

无报告的一项已由 [`Fine.zero`](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/Decay/Deficit/Fine/Zero.lean) 证明，保留 `FineZero` 的量词，$c=1/32000000$，只需 $k\ge1$。这部分只用消常数，故可略过高阶插值。

1. `Stencil.action` 把核作用写成固定偶位移的混合差分。对角原子单独计费，逐槽的系数上界总和至多 $1+27\max(1,b)$。
2. `exists_end` 按最宽格胞逐个展开，停下时，剩余各槽的 $100d_i$ 小于当前直径，已展开各槽的 $102d_i$ 不小于当前直径。此后才分二进档。
3. 在直径档内，九个投影都隔开的槽按各自尺度收回，见 `kernel_point`。其余小槽取一个未隔开的投影和伙伴，固定两端的位移选项。`cut_rate` 取一个有向割，割上独立约束获得至少四分之一的对数增益。`price_trade` 从位置秩积分中留出 $1/20000$ 的指数余量。`box_sum` 合计每槽的平方增益为 $(d_i/L)^{1/16000000}$。
4. `Data.block` 固定一侧的首槽格盒，以平方和计一块。`Data.absolute` 借相邻格盒的有界重数对另一侧一致求和，留下可求和的 $2^{-k/2}$，其中 $L=R/2^k$。

真面条件估计用下面两个接口。两项都已在 Lean 中由 `Setting` 证明。应用所需的两槽低阶界在镜像矩的连通分量内单独处理。

* [全盒](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/Decay/Deficit/Fine/Past/Result.lean)先对每个行输出选取达到矩范数的真面检验 $Z$。与 Appell 表的配对等于多一个固定槽的累积量，见 `Fine.mean_table`。分离时，先把其余槽的乘积连同待估平滑误差投到过去。投影的平方由整面 Markov 性写成原读数与反射读数的乘积。反射一侧允许再作整体平移，故可用 `Mirror.Merge.separate`。平滑阶增至原来的 $q$ 倍，抵消将 $Z$ 截到 $s^{-(q-1)}$ 的费用，其中 $s$ 为原增益的平方根。`Fine.Past.fine_point` 取 $c=1/32000000$，允许没有高频槽。再用 `Terminal.FinePoint.coarse` 可把矩移到平方和之外。
* [单槽薄层](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/Decay/Deficit/Fine/Thin/Result.lean)保留 $8d\le w$ 和 $d\le w(R/w)^{-\epsilon}$。把读数投到中间面，单槽合并的费用恒为一，得到 $q,2q$ 阶上界 $B=C(R/w)^2/\sqrt{R^3}$。对支撑半径 $s$ 的消矩行，记 $a=(s/w)^t$。以 $B/a$ 截读数、以 $a^{-2(q-1)}$ 截检验，两项尾误差合计至多 $2aB$ 乘行的一次范数。分离消矩在阶数 $2qt$ 给出同阶上界。将第 $l$ 阶消矩行减去其两倍伸缩的 $2^{-l}$ 倍，余项消到第 $l+1$ 阶。对 $l>t$，下一尺度系数至多 $2^{t-l}\le1/2$，可逐阶降到 $t+1$。`Fine.Thin.fine_layer` 可取 $t=1+\lceil2/\epsilon\rceil$，行的最低阶与矩阶 $q$ 无关，结论保留 $d/w$ 的一次幂。

## 七、镜像矩（Mirror）

`Deficit.mirror_moment`（`87e84d2a`）已在 `Setting` 下证明本节实际接口，`Subspace.result` 用它和 `Fine.Past.fine_point`、`Fine.Thin.fine_layer` 得到 `Terminal.Subspace`。完整论证见 [deficit-mirror.md](deficit-mirror.md)。原页的负幂依赖平移校正 $J$：没有它，高斯模型中三枚以上的分量是 $O(1)$。

**5200–7800 行，最难。** 依赖一、四、五、六。来源 `slow/exchange.md` (2)，`slow/doublet.md` 的分拆与计数。

$U$ 为粗格方向上的坐标，$\Theta$ 为对真面的反射，$R_*=U\cdot\Theta U+J+\Theta J$ 是校正后的交叠，$F$ 有 $f$ 枚槽，$t$ 枚例外。

```lean
theorem mirror_moment : ∃ κ' > 0, ∃ C, ∀ ε, ∃ C_ε, ∀ f b, f + b ≤ N^κ' →
  |E (F · ΘF) * R_*^b| ≤ C_ε^(f+b) * (f+b)^((f+b)/2) * N^(C*((ε+η)*(f+b)+t))
```

步骤：连通分拆；小尺度上每侧独立更新；位置计费；$m\ge3$ 枚的分量付 $N^{-cm}$；$l^{l/2}$ 只来自单枚与两枚分量的配对数。陈述须对一般行核成立（支在格胞内、尺寸 $d^{-3}$、消去大格胞上的低次多项式），否则模块九的频带版不成立。

## 八、筛选（Screen）

**2100–3400 行。** 依赖一、二。来源 `P/coarse.md` (1)，`P/prune.md` (6)，`P/companion.md` (1)。

```lean
theorem screen : ∃ β > 0, ∃ 有限族 (b, Π_b, 粗格表 U_b), 每个 j ∈ [L,J] 至多 j^C 份, ∃ ζ_b : {0,1} 值,
  ζ_b 只依赖 Π_b 后方自旋与至 b 的报告 ∧ ∑_b P(ζ_b = 0) ≤ exp(-L^β) ∧
  (除同量级概率) ∀ s ∈ 段 b, ∀ r ≤ C*j, (E_s^{⊗2} ζ_b ζ_b' |(m-u_s)·(m'-u_s)|^(2r))^(1/(2r)) ≤ j^0.53
theorem keep (g₀) : ∃ g 递减 {0,1} 值, 1_G = g_end ≤ g_s ≤ 2 P(ζ_b = 1|·) ∧ E_s^G ≤ Ẽ_s ≤ 4 E_s[ζ_b ·]
```

$m=\mathbb E[U\mid\Pi_b]$，$u_s=\mathbb E_sU$。$g_0$ 可含 $\{|T_1|,|T_2|\le n^{\epsilon}\}$，失败概率由磁窗的偶矩界支付，见 `OrderedPhase/Flat/GaussianMoment` 的 `even_moment_le_at_scale`。交叠的 $\sqrt p$ 增长不能放宽成 $p$。

## 九、终止输入（Terminal）

**4300–6600 行。** 依赖四至八。来源 `slow/subspace.md` (2)，`slow/fold.md` (3)、(4)，`slow/translate.md` (1)、(5)，`slow/junction.md` (3)。

```lean
theorem terminal : ∀ P, 除概率 O_P(j^(-P)), ∀ L ≤ j ≤ J, ∀ s ∈ 段 b, ∀ I,
  (低阶前提: 长 ≤ 10*R*j^(-A+2) 的区间上 ‖K^G_s b'‖₄ ≤ j^(-200), b' = 2, 3) →
  ‖E_s[ζ_b (D_{j,I} W_j^G)(D_{j,I} W_j^G)ᵀ]‖₄^(1/2) ≤ j^(0.39*j) * w(I)^(1/16)
```

槽取自当前面前方至少 $\tfrac12Rj^{-A-1}$ 处，$j=J$ 时允许同面。$D_{j,I}$ 含指数形状权 $\sqrt{\rho_j}$。低阶前提由公共停时保证，不循环。先证混合投影 $j^{0.29(c+f)+0.001j+Ct}$，再撤去粗细分解，最后加标号。标号的指数须与 $A$ 无关。

## 十、远端行（Far）

**3800–6500 行。** (a) 依赖二、三，与模型无关；(b) 另依赖九。来源 `slow/far.md` (4)，`slow/cap.md` (1)。

```lean
theorem far_rows (hC : ‖C‖_{7/2} ≤ c_*) : ∃ ξ > 0,                                                          -- (a)
  ‖‖Q‖₂‖_{L^p} ≤ C_p * m_*^(-ξ) *
    ‖‖Q‖₂ + ‖Q̄‖₂ + ‖E‖₂ + m_*^2*c_*‖L‖₄ + d_*^2 + f_*^2 + m_*^2 * max_j ‖N_j‖₂^2‖_{L^p}
theorem cap : 每段可按停时再分至多 j^C 子段, 其上 Ẽ_s[Y_s Y_sᵀ] ≤ C_I ∀ s ∧                                 -- (b)
  ‖C_I‖_{7/2}^(1/2) + ‖子段内的筛选扣除‖_{7/2}^(1/2) ≤ j^(-0.03*j) * w(I)^(1/1000)
```

$Q,\bar Q$ 是列侧、行侧平方函数，$C$ 支配行侧，$L$ 支配尚存列，$E$ 是全部冻结行的粗上界，$d_*,f_*$ 是两种有限变差的费用。

### 远端行的离散形式

在有限树上，$M_{j+1}-M_j=\varepsilon_jN_j+F_j+D_j$，$0\le j<K$，$\mathbb E_j\varepsilon_j=0$，$\frac12\le|\varepsilon_j|\le\frac32$。$N_j,A_j$ 在第 $j$ 步已知，$D_j$ 在第 $j+1$ 步已知，$Q=\sum N_j^*N_j$，$\bar Q=\sum N_jN_j^*$。因 $N_j$ 可预测，列的选取、门槛停时都用 $Q$ 含第 $j$ 步的值，没有跳跃误差。与原页相比改动两处：

* **多一项 $m_*^2\max_j\|N_j\|_2^2$。** 没有它不成立：一步、一维，$N_0=1$，$D_0=-\varepsilon_0$，则 $M=0$，$Q=\bar Q=d_*=1$。对于原信号，固定 $R,n$ 后可令报告增益趋于零。含 $v$ 的实际噪声不能这样处理，按下述修订计费。
* **分割可漏掉每段的末步。** $F$ 的分解只须在每段除末步外成立，末步的 $\varepsilon_jN_j$ 直接由上项支付。

**实际报告的末步。** 采用题源 `cba56bb8` 的[离散远端行的末步](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/cba56bb8f794c2c85644394a5ca22cd961c062de/research/ising-to-o-n/work/non-gaussianity/onset/jump.md) (1)–(5)。取 $b,r\ge1$，仅要求 $\|N_j X\|_2^2\le b^2 r^{99/200}S$，其中 $\|X\|_\infty^2\le b$、$\|X\|_2^2\le r$。每段只有一个末步，末步总费用至多 $\tfrac94 n' b^2 r^{99/200}S$，其中 $n'$ 是段数。用七、八次范数分解控制这项。删行需要同一试验在低一至三阶的逐时静态界。保留事件仍可读最后一枚报告。

**同一面上的最后一轮。** `Joint.Last.current`（`59a3c2d7`）实现题源 `0efe7fe0` 的[末轮估计](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/0efe7fe0e6b341ed9a7388ef8c643cd776a61a8f/research/ising-to-o-n/work/non-gaussianity/onset/last.md) (1)–(4)。当面内已有读完的槽，取该面末轮的首枚报告编号减一为 $j$。终点质量对应 $j+1$ 的存活度，此时各槽仍至少为 $1/2$。固定 $R$ 后选足够大的 $m$，将当前保留律下的非负期望控制在第 $j$ 步宽泛函的八倍以内，再由宽 Gram 控制一至三阶 Appell 表的平方和。取形式对数得二、三阶累积量的差。检验可取宽度指数 $\delta/2$，只用 $k$ 以前的宽 Gram，故首个失败点也在内。`Joint.Finish.column_change`（`60142dfd`）按这个指数接入 `Current` 和保留低阶子表的 `Control.Screened`。

### 小秩处的有限变差

原页把 $D$ 的费用估为 $C\sqrt k\,m^{-0.02}$，实际得到的是 $Cd_*^2r^{13/28}\log^2$，$r\le km^{2\tau}$。当 $k$ 小于 $m_*$ 的一个小幂时，前者不能由后者推出。补法如下，单位取 $d=1$，$k<m_*^{0.05}$，此时没有移除行，$H=1$。

1. 对区间 $[a,b)$，若有分解 $D_j=\sum_{t(i)=j}U_i^*V_i$ 且 $\|U\|_7\|V\|_8\le\eta$，称它便宜，$\eta=m_*^{-0.15}$。自左向右分段：$[a,j)$ 便宜时第 $j$ 步仍归当前段，否则另起一段。$D_{j-1}$ 在第 $j$ 步已知，故归属适应。每段去掉末步后便宜。
2. 除最后一段外各段都不便宜。取整段的分解，$\|U\|_7\|V\|_8\le1$，以 $U_B$ 表段内的行。$\sum_B\|U_B\|_7^7\le\|U\|_7^7$，故至多 $\eta^{-7}+1$ 段。
3. 取 $\varphi=m_*^{-0.03}$。$\|U_B\|_7\|V\|_8>\varphi$ 的段至多 $\varphi^{-7}$ 个，每段用 $|D_Ix|\le\eta|x|$；其余段用 $|D_Ix|\le\|U_B\|_7|V_Ix|$ 并对 $I$ 求平方和。于是
$$
 \sum_I|D_Ix|^2\le\bigl(\varphi^{-7}\eta^2+\varphi^2\bigr)|x|^2\le2m_*^{-0.06}|x|^2 .
$$
   对 $r\le m_*^{0.05+2\tau}$ 枚切向量求和，得 $Cm_*^{-0.009}$。
4. 段数增至 $m_*^{1.05+\nu_0}$，端点项由 $\|L\|_4\le m_*^{-2}$ 支付，末步由上节的新项支付。$F$ 在细分后仍按原来的每一段估计：细分只把行分块，两种范数都不增。

$k\ge m_*^{0.05}$ 时用原页的估计。在算子范数与平方和之间按奇异值切分，指数得 $r^{99/200}$，仍小于 $\sqrt k$ 的一个负幂倍。

## 十一、观察方程（Ladder）

**5500–9400 行。** 依赖二、三、四。来源 `P/change.md` (3)，`P/companion.md` (2)–(5)，`P/phase.md` (1)–(3)，`P/insert.md` (4)、(8)、(9)，`slow/triangle.md` (2)–(4)，`P/pinch.md` (5)–(8)。

1. **微分。** $\Gamma_s(z,w)=\widetilde{\mathbb E}_s[\mathcal W_s(z)\mathcal W_s(w)]$ 与单列 $B_s(z)=\mathbb E_s^G[T\mathcal W_s(z)]$ 的方程。`T = 1` 时即 `single.md` (5)，应一次对一般 $T$ 证明。
2. **余项。** 只有这两条方程因三阶截断而有余项，每步 $O_{R,n}(m^{-3/2})$，总计 $O_{R,n}(m^{-1/2})$。
3. **终点分摊。** 每份表有自己的随机终点，上一阶的平方积分至多为 $\frac{\mathrm e}{j+1}$ 乘下一阶。
4. **低阶插入。** 除向上一阶的导数外，全部噪声与漂移的费用至多 $C\varepsilon_0L^3v_0^{-6}B$，与 $J$ 无关，并可按停时切段再得 $m_*^{-\zeta}$。

```lean
theorem insert_cost : [‖H - √λ ∇Γ‖₄] + [‖H^z - H‖₄] + [‖H^w - H‖₄] + [𝒩(F)] ≤ C*ε₀*L^3*v₀^(-6)*B^(α₁+α₂)
theorem endpoint_share : ∫ ∑ i ∈ 活动, λ i ∑ x, w_x(s) |B_{j+1}(s;i,x)|^2 ds ≤ e/(j+1) * A_{j+1}^2
theorem low_order : 停时前 ‖(T₂)_I‖₄, ‖(T₃-K₃)_I‖₂ 的漂移与鞅由下一阶及已停止的量控制
```

## 十二、停止与收口（Stop）

**4500–7800 行。** 依赖全部。来源 `P/controller.md` (5)，`P/single.md` (1)、(2)，`active.md` (6)–(9)。

```lean
theorem joint_stop (P) : 公共停时 σ 提前触发的概率 ≤ C_P * n^(-P), 且 σ 前
  Z_I + V_I ≤ C*w(I)^(δ/2) ∧ ‖(T_b)_I‖ ≤ C*n^(-d_b)*w(I)^(δ/2) ∧ ‖P_s A_{s;I,I} P_s‖₄^(1/2) ≤ C*w(I)^(δ/2)
theorem response_stable (P₀) (|T| ≤ 1 于 G) : E^G sup_t ‖Z_t - Z_0‖^2 ≤ C_{P₀} * (τ + n^(-P₀))
theorem deficit_at_record (C₀) : ∃ φ, IsWindow φ ∧ ∃ c > 0, ∃ R₀, ∀ R ≥ R₀, IsRecord b (1+η) C₀ R →
  c ≤ 1 - (∫ X^4)/3
```

**收口已核。** 取 $M=n^\epsilon$，对 $T_k/M$ 用 `response_stable`，$k=1,2$。它给出至 $\sigma$ 的 $c_k(t)$ 与 $(\pi_t/\pi_0)c_k(0)$ 之差的平方平均，其中 $\pi_t=\mathbb P_t(G)\ge\tfrac12$。两份误差都小的位置上 $c_1c_2\ge c\,b_R^2$，其余位置 $c_1c_2\ge0$。代入 `budget` 与 `source_cov`：
$$
 \frac{C}{M^2}\Bigl(1-\tfrac13\mathbb EX^4\Bigr)\ge\frac{c\,\tau n^{-a}}{M^2}
   -C_{P_0}\tau\bigl(\tau+n^{-P_0}+\nu(G^c)^{1/2}\bigr).
$$
先取 $P_0$，再取 $n$，最后取 $\tau$，右端为与 $R$ 无关的正数。$T_k$ 只差一个 $n$ 的小幂就有界，所以开关不必要。

### 十二的分解

由 `CumulantStart`、`TerminalStart`、`Terminal`、`Cap`、`Keep`、`FacesExist` 和 `Ladder/` 推出 `Response`。文件在 `Deficit/Stop/`，另有 `Row/Far`。

**空间。** `Cell J K V` 是阶数至多 $J$ 的表连同一个终点 $e\le K$。每点在自己的 $m$ 次读取中存活度由一线性降到一半，再随末次读取归零；表的存活度是各槽之积，终点的质量是存活度的减量。权的平方为 $\rho_r(\mathbf x)/(r!\,v^{2r})$ 乘终点质量。冻结矩阵 $\mathbb A_k$ 的元取在时刻 $\min(k,e_a,e_b)$，冻结列 $\mathbb Z_k$ 同理。第 $k$ 步只改变 $e>k$ 的行列。基准树是停止后的保留律 `Ladder.Low.Stop.chance`：停止以前是保留律本身，停止以后的漂移取零，故各记录的权恒正。噪声是 $y-\bar r$，在保留律下中心。读到原律时用 $\pi_k\ge\frac12$，概率至多加倍。

**噪声只有一份。** 噪声系数 `Walk.heat` 对两张表对称，既是行侧的上升也是列侧的上升，相差低阶插入。故矩阵鞅的两份平方函数是同一份，记为 $\|\mathbb H\|_4$，不必另付转置后的展开。

**时刻零。** `Terminal` 只管离当前面有空带的表。时刻零没有已读的面，$L\le r\le J$ 的全部表由新增的 `TerminalStart` 给出，见 `Interface/Start.lean`：镜面放在整个薄层后方，与起始表同一论证，阶数 $r$ 的费用 $r^{0.4r}$。`CumulantStart` 的第二式对 $\nu$ 本身取二阶矩，只有中心用倾斜后的态，这样才能用于较大的权 $g_0$。

| 步 | 内容 | 文件 | 状态 |
| --- | --- | --- | --- |
| 1 | 终点质量，下一阶由各槽分摊 | `Endpoint` `share_le` | 已证 |
| 2 | 槽的独立终点之最小值 | `Slot` `min_mass` | 已证 |
| 3 | 取出大名次的标签 | `Insert` `insert_alternative` | 已证 |
| 4 | 继续上升的行，$S_4$ 范数得因子 $\sqrt\tau\,v$ | `Rise`、`Frozen`、`Matrix` `rise_pair_norm` | 已证 |
| 5 | 累计扣除与当前表由起点、噪声、漂移支配，按矩陈述 | `Deduct`、`Dominate`、`Noise`、`Block` `block_bound` | 已证 |
| 6 | 同上，至公共停止 | `Halt` `halted_bound` | 已证 |
| 7 | 附加噪声的条件 Cauchy | `Cauchy` `sum_sq_le_top` | 已证 |
| 8 | 两标号矩形全部冻结行的粗上界 | `Rough`、`Martingale`、`Cross` `rough_cross` | 已证 |
| 9 | 空带行估计由门槛回到矩 | `Row/Lambda`、`Row/Moment`、`Row/Far` `far_rows` | 已证 |
| 10 | 终止的行，矩阵侧，一段时间上的系统 | `Span`、`Far`、`Stretch`、`Terminal` `rows_le` | 已证，漂移的分段是假设 |
| 11 | 单列，上升部分已吸收 | `Segment`、`Column` `column_le` | 已证 |
| 12 | 由一阶冻结列读出各自时刻的响应 | `Read` `read_le` | 已证 |
| 13 | 对表即两张三阶校正表之积的均值，核、对称、逐步等式 | `Bridge`、`Kernel`、`Heat` `pair_step` | 已证 |
| 14 | 初值按阶数求和，代入模型 | `Order`、`Initial`、`Sum`、`Submatrix`、`Short`、`Level`、`Start`、`First` `first_norm` | 已证，由 `CumulantStart`、`CumulantLow`、`TerminalStart` |
| 15 | 共同常数的吸收，停止概率，二进标号 | `Absorb` | 已证 |
| 16a | 漂移按时间分段：有限项加逐步余项，经两侧收缩换到冻结矩阵的行列 | `Ladder/Cut` `segments`、`Remainder`、`Divide` `divided_drift` | 已证 |
| 16b | 存活步上 `Walk.rest` 等于各项漂移之和加余项，各项费用按矩由停止的量控制 | `Joint.charged_rest`、`Joint.insert_cost`、`Balance.paired` | 已证，末步用 `Joint.jump_price` |
| 17 | 二、三阶的相位表 | `Ladder/Low/Close` `Stop.low_order`、`Joint.Live.Ready.result` | 已证，末轮用 `Joint.Last.current` |
| 18a | 噪声分成上升、低阶插入与空带三部分 | `Climb` `climb_norm` | 已证 |
| 18b | 两标号矩形至公共停止的粗上界，按矩陈述 | `Rectangle` `frame_bound` | 已证 |
| 18c | 一组空带行的当前表与扣除由无终点的表支配 | `Group` | 已证 |
| 18d | `Cap` 的各片相加，得每组行的适应条件；代入 10 | `Match`、`Shelf`、`Shelter` `shelter_of_cap`、`Terrace`、`Ledge` `rows_le` | 已证，漂移的分段是 `Terrace.segments` |
| 18e | 保留事件：全部试验与两块的界同时成立，两块的尾概率 | `Event` `exists_event`、`Source/Tail` `block_tail` | 已证 |
| 19 | 全部门槛合取，15 的假设由 5–11、16–18 验证 | `Balance.Run.close` | 已证，三个门槛族使用同一停止律 |
| 20a | 列作为向量鞅，噪声分成三部分，列的改变量 | `Vector`、`Single`、`Ascend` `ascend`、`Change` `change_le` | 已证 |
| 20b | 由两列的改变量推出 `Response` 与 `HasDeficit` | `Answer`、`Response` `has_deficit_of_change` | 已证 |
| 20c | 两列的改变量 `ColumnChange` | `Stop` | 已证，`Joint.column` 和 `Deficit.column_change` |

第 16 至 18 步之间没有循环：每一步只用停止以前的确定门槛和共同常数 $B$ 的定义，第 19 步才吸收 $B$。

### 收口的确切输入

基础定义在 `Deficit/Base/`：`Report`（报告树、后验、保留后验）、`Tensor`（累积量、Appell 表、三阶校正表、单槽展开）、`Norm`（Schatten 范数）。各模块应直接引用。

不归一，记 $v=\mathbb E(s^i_f)^2$，$V$ 为薄层格点，$|V|\ge\theta_0n^{-a}R^3$。`response_stable` 按下式陈述，时钟藏在内部。存在 $\eta_1>0$，对 $\eta\le\eta_1$、任意 $C_0$ 与磁窗，存在与 $n,\tau$ 无关的 $c_1>0$，使对任意 $P_0$ 及充分大的 $n$，存在 $C_n$，对任意 $0<\tau\le1$ 和充分大的纪录 $R$，有报告树、`{0,1}` 值的 $G$ 和适应的存活指示 $\alpha_k$，满足：

1. 每点读 $m$ 次，$g_k^2\le\tau/(Ym)$，且 $\mathbb E\sum_k\alpha_kg_k^2\ge c_1\tau|V|/Y$。
2. $\mathbb P(G^c)\le n^{-P_0}$；$G$ 上 $|T_1|,|T_2|\le nv$；$\alpha_k=1$ 时 $\mathbb P_k(G)\ge\tfrac12$。
3. 对 $T=T_1,T_2$，$\frac1m\sum_k\mathbb E\,\alpha_k|c^G_T(k)-c^G_T(0)|^2\le Yv^2(C_n\tau+n^{-P_0})$，两处都取第 $k$ 步所读的位置。

其余输入是模块一的 `source_cov`、`tilt_nonneg`、`source_lower`、行和 $\sum_y\operatorname{Cov}(q_x,q_y)\le CY$、$\mathbb ET^4\le Cv^4$，以及模块二的 `budget` 和下述形式的 `dual_mass`。每个位置可取自己的时刻 $\kappa_x$，$F$ 可用全部报告：
$$
 \sum_x\mathbb E\bigl|\mathbb E_{\kappa_x}[F(q_x-\mathbb E_{\kappa_x}q_x)]\bigr|\le\|F\|_2\Bigl(\sum_{x,y}\operatorname{Cov}(q_x,q_y)\Bigr)^{1/2}.
$$

**推导。** 记 $\beta=c_0b_Rv$ 为初值下界，$e_k$ 为 $c_T(k)-(\pi_k/\pi_0)c_T(0)$。两份 $|e_k|\le\beta/4$ 时 $c_1c_2\ge\beta^2/16$，否则用 $c_1c_2\ge0$，所以总有 $c_1c_2\ge\frac{\beta^2}{16}-\frac\beta4(|e^1_k|+|e^2_k|)$。由 `active.md` (3) 把 $e_k$ 分成三份，首末两份用 `dual_mass`，中间一份用第 3 条和 Cauchy，得 $\frac1m\sum_k\mathbb E\alpha_k|e_k|\le(|V|Y)^{1/2}v\,\varepsilon$，其中 $\varepsilon\le C'n^{1-P_0/4}+(C_n\tau+n^{-P_0})^{1/2}$。因此
$$
 \operatorname{Cov}(T_1,T_2)\ge\frac{\tau|V|}{R^3}v^2\Bigl[\frac{c_0^2c_1}{16}-\frac{c_0}{2}\,\theta_0^{-1/2}n^{a/2}\varepsilon\Bigr].
$$
取 $P_0=12$，再取 $n$ 大、$\tau$ 小，方括号为正。这一形式不用时钟的伴随估计。

## 接口文件

`Deficit/Interface/` 中的命题为准，正文的 Lean 片段只是概要。

| 模块 | 文件 | 命题 |
| --- | --- | --- |
| 一 | `Source` | `SourceDeficit`、`SourcePositive`、`SourceMoment`、`SourceLower`、`SourceRow`，均已证 |
| 二 | `Report` | `Posterior`、`Budget`、`Mass`，均已证 |
| 五 | `Cumulant` | `CumulantSquare`、`CumulantLow`、`CumulantBox`、`CumulantExcept`、`CumulantStart` |
| 六 | `Fine` | `FineCoarse`、`FineLow`、`FineZero`，行核类 `Local`、`High`、`Low` |
| 七 | `Mirror` | `MirrorMoment` |
| 八 | `Screen` | `Report.Keep`、`FacesExist`、`Screen` |
| 九 | `Terminal` | `Terminal` |
| 十 (b) | `Cap` | `Cap` |
| 十二 | `Stop` | `Response` |

**离散化的余项。** 报告是离散的，保留事件 $G$ 可以由最后几枚报告决定，这时附加漂移 $v_k$ 不随 $m$ 变小，不能把单步按 $g_k+|v_k|$ 展开到二阶而丢掉三次项。中心仍取精确的三阶截断，只把余项分开。单步信号 $r=gq+v$，$\theta=(y-\bar r)/(1-\bar r^2)$，$R=R^g+D$。

* **含 $g$ 的项。** 二阶以后至少带一个 $g_k$ 的项至多 $C_{R,n}\,g_k(g_k+|v_k|)^2$，其和随 $m\to\infty$ 趋零。
* **纯 $v$ 的项。** 不在 $\ell^1$ 中展开。乘一张低阶表（一至三阶，平方和范数 $\alpha$，带标号时另有 $w(I)^{\delta/2}$）是全部阶数加权直和上的有界算子，范数至多 $C\alpha L^3v_0^{-3}$，所以 $\exp$ 减去一阶部分为 $O(\alpha_k^2L^6v_0^{-6})$，合计由 $\sum\alpha_k^2\le e^{-L^\beta/2}$ 支付，是总变差很小的漂移。

只须在 $|\bar r_k|>\frac12$ 时停止。不必把报告加细，也不必让 $G$ 光滑。

## 分工与次序

| 模块 | 行数 | 依赖 | 可否立即开工 |
| --- | --- | --- | --- |
| 一 Source | 3500–6500 | `Growth` | 可 |
| 二 Report | 2500–4000 | 无 | 可 |
| 三 Schatten | 4300–7600 | 无 | 可 |
| 四 Table | 3900–6400 | 无 | 可 |
| 五 Cumulant | 4200–7300 | 一、四 | 接口定稿后 |
| 六 Fine | 5400–8900 | 一、四、五 | 接口定稿后 |
| 七 Mirror | 5200–7800 | 一、四、五、六 | 接口定稿后 |
| 八 Screen | 2100–3400 | 一、二 | 接口定稿后 |
| 九 Terminal | 4300–6600 | 四至八 | 接口定稿后 |
| 十 Far | 3800–6500 | 二、三、九 | (a) 可 |
| 十一 Ladder | 5500–9400 | 二、三、四 | 张量代数定稿后 |
| 十二 Stop | 4500–7800 | 全部 | 收口可先作条件定理 |

1. 先写 `Deficit/Interface.lean`：`Setting`、参数结构、表与权、`partition_tensor` 的定义，以及五至十二的陈述作为具名 `Prop`。
2. 同时证收口的条件定理：由 `response_stable` 和模块一、二推出 `deficit_at_record`，约 1000–1800 行。它检验接口是否够用。
3. 关键路径是一（谱锥）、五、六、七、九、十二。最先应试写五的逐层合并和七的计费，两者决定总量能否守住。

## 不完整之处

1. **格点谱锥。** `ward/flux/cone.md` 只写 XY 与 Ising 自由态。一般 $N$ 及对角面 $e_2+e_3$ 只断言「同样」。证明看来可搬，需补全。
2. **对角层的 Markov 性。** `branching.md` (5) 要用，本仓只有坐标层（`Stiffness/Markov/Half`）。
3. **逐层合并的账目。** `branching.md` (2) 的容量重置、分支数和支撑半径只有描述。
4. **三个独立约束。** `bulk.md` (3) 引 `orthogonal.md` 的伙伴核对，只写「同一核对」，须重写。
5. **例外槽的计数。** `fold.md` (5)、(6) 只写相对前页的改动。
6. **频带版镜像矩。** `subspace.md` 只逐项口述，故模块七须对一般行核陈述。
7. **标号的指数。** 若用仿射行加标号，得到的幂约 $10^{-5}$，须先定 $\delta$ 再定 $A$，否则与 $A\delta\ge10^8$ 冲突。

以上都是待补的论证，尚未见反例。最险的是第 3 条与模块七。

## 耦合副本的想法

取两份独立副本，$q,\tilde q$ 逐点耦合，$S=\sum_xq_x\tilde q_x$，$t\ge0$。给定每点的无序对，次序是铁磁符号，$e^{tS}$ 只读无序对，所以
$$
 N(t)=\frac{\mathbb E^{\otimes2}[\tfrac12(T_1-\tilde T_1)(T_2-\tilde T_2)e^{tS}]}{\mathbb E^{\otimes2}e^{tS}}\ge0,\qquad
 N(0)=\operatorname{Cov}(T_1,T_2),\quad N'(0)=-\sum_x\operatorname{Cov}(T_1,q_x)\operatorname{Cov}(T_2,q_x).
$$
$t=\tau/Y$ 时一阶项为 $-c\tau$。若 $|N''|\le CY^2$ 在 $[0,\tau/Y]$ 上一致成立，立得矛盾。没有闭合：

* **$t=0$ 处成立。** $N''(0)$ 的各项都由 $\sum_{x,y}$ 的零场量控制，量级为 $Y^2$。
* **不归一不行。** $\log\mathbb E e^{tS}\asymp t^2\sum C_{xy}^2$，在 $b_R\asymp1/R$ 时为 $\tau^2R$，发散，故必须用归一后的量。
* **$t>0$ 时缺三阶量。** 需要耦合态中 $K_{T,x,y}$ 对相近的 $x,y$ 有平方和界。正关联只给 $\operatorname{Cov}_t(q_x,q_y)$ 的一次均值和 $|K_{T,x,y}|\le C\operatorname{Cov}_t(q_x,q_y)$。由此得到的平方和在小间距发散。即使另设 $\mathbb E|K_{T,x,y}|$ 保持零场量级，插值后各二进尺度的贡献仍相同，恰差一个 $\log R$ 或 $R^{C\eta}$。
* **粗化不行。** 把 $S$ 换成块平均之积，非对角项 $q_x\tilde q_y+q_y\tilde q_x$ 对次序是反铁磁的，$N\ge0$ 不再成立。因此矛盾必须来自格点尺度，不能在连续极限里得到。

所缺的正是模块五至十二所证的内容。可取的副产品是 `dual_mass`，以及「只需多数位置上两份协方差同时不小」这一弱形式。

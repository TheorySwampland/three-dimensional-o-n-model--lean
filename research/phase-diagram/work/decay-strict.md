# 三、四分量的严格幂次

**已证。** 第 2 项在 $N=3,4$ 时，存在 $\epsilon,C>0$，对所有正整数 $R$ 和每根轴同时有 $G_{\pi_N}(Re_i)\le CR^{-1-\epsilon}$，盒和至多 $CR^{2-\epsilon}$。见 [Result.power_at_star](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/Decay/Result.lean)（`0ab588f7`），其中二分量引用 `Planar.star_power`。对每个三、四分量的 `Threshold.BoundaryState` 还有 `Result.power_of_boundary`。

[Deficit.column_change](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/Decay/Deficit/Result.lean) 在 `Setting` 下给出两列变化，经 `has_deficit_of_change` 得到第九节的 `HasDeficit`。`Result.strict_of_deficit` 在二进尺度合并增长、跳跃和快纪录处的损失，`Result.power_of_loss` 回到全部正整数半径。`HasDeficit` 对足够晚的快纪录给出条件不等式，结论不要求快纪录无限多次出现。下文的行数、原先的分工与存疑项保留作依赖调查记录。

数学依据是题源 `4730c9d` 的 `research/ising-to-o-n/work/`。下文的页名都相对这个目录，`NG/` 表示 `non-gaussianity/`。主页是 `NG/summable/strict.md`。行数按本仓已有模块折算，没有试写，只能当量级用。

## 结论

* 整条链在任何 `Threshold.BoundaryState β ν` 上成立，即零磁化、纯、平移不变且磁化率发散的态。不用 W、快纪录无穷多或 $\beta_*=\beta_c$。
* 除快纪录的四阶亏损外，其余部分约 1.0–1.6 万行。其中三段换成了短得多的论证，不再需要 `NG/arrival/radial.md`、`NG/tensor/` 各页和 `ward/peak.md`。
* 快纪录的四阶亏损（第九节，`NG/positive/active.md`）约 5–8 万行，仍是最大的一块。拆分见[四阶亏损](deficit.md)。
* 先证条件定理 `strict_of_deficit`，把第九节作为唯一前提隔开。研究端核过，`active.md` 就是现有的短版，这一节属于已有候选证明、待译，不是缺口。

$N=3,4$ 只在两处使用：逐项积的半正定（第七节）和两块振幅的正关联（第九节）。其余各节对所有 $N\ge2$ 成立，可与第 1 项共用。

## 与原页不同之处

1. **振幅。** 原页的 $M_j$ 来自 `radial.md`，要格点 Laplace 能量、齐次分布和双 Laplace 支撑，约 1.2–2 万行。改用 $D_j=2j-\log_2X_{2^j}$，即 XY 全温段已采用的量。一步平坦的极限是自由场，所以 $D$ 渐近不减，合并时只多付 $o(1)$ 每步。
2. **平坦处二荷的增长。** 原页用 `tensor/apply.md` (3)，需要十五页张量链，粗估 2.5–4.5 万行。这里只需要一访核对两个普通变量分别调和，见第六节。
3. **内端的普通增长。** `NG/reconnect/product.md` (5) 用了 $X_r\asymp r^3g_r$，要 `NG/twoplane/average.md` (1) 的远端平均。改为保留 $X_r/r^3$，它本来就由 $2^{-D}$ 控制，见第七节。
4. **宽纪录的存在。** `NG/twoplane/current.md` 用角流的逐点下界 `ward/peak.md`。这里只要有任意晚的一处宽纪录，一次 Ward 恒等式加逐腿界即可，见第八节。

## 记号

$z=s^i+\mathrm is^j$，$g_R=$ `axial`，$b_R=$ `double`，$H_{uv}(x)=\langle z_x^2\bar z_u\bar z_v\rangle=$ `Growth.triple`，$X_R=$ `susceptibility ν R`。取 $\rho=5/2$，$0<\eta<1/10$，并置
$$
 D_j=2j-\log_2X_{2^j},\qquad \lambda_j=D_{j+1}-D_j,\qquad
 B_j=\log_2b_{2^j}+(1+\eta)j,\qquad C_j=\log_2b_{2^j}+\rho j .
$$
$B_j=\max_{i\le j}B_i$ 称为快纪录，$C_j=\max_{i\le j}C_i$ 称为宽纪录。$b$ 不增，所以二进纪录在全部整数半径上满足 `IsRecord`，常数至多为 $2^{\rho}$。

## 一、合并（Merge）

纯实数列引理，**需证** 350–500 行，来源 `strict.md` 后三节。

```lean
theorem loss_linear {b D : ℕ → ℝ} {η δ : ℝ} {k j₀ : ℕ}
    (hb : ∀ j, 0 < b j) (hm : Antitone b) (hδ : 0 < δ) (hη : 0 < η) (hη' : η < 1/10) (hk : 1 ≤ k)
    (drift : ∀ ε > 0, ∀ᶠ j in atTop, -ε ≤ D (j+1) - D j) (step : ∃ K, ∀ j, D (j+1) - D j ≤ K)
    (fast : ∀ j ≥ j₀, Fast η b j → δ ≤ D (j+1) - D j)
    (grow : ∀ j ≥ j₀, Wide b j → D (j+1) - D j < δ → B η b j + η*k/2 ≤ B η b (j+k))
    (jump : ∃ c > 0, ∀ r ≥ j₀, ∀ j ≥ r, Wide b r → D (j+1) - D j < δ →
      c * 4^(-((j:ℝ) - r + D j - D r)) * b r ≤ b j)
    (wide : ∀ n, ∃ j ≥ n, Wide b j) :
    ∃ ε > 0, ∃ C, ∀ n, ε * n - C ≤ D n
```

1. **空档。** $r$ 为宽纪录，$(r,s)$ 内没有宽纪录。对其中 $\lambda_j<\delta$ 的 $j$，$C_j<C_r$ 与 `jump` 给 $(\rho-2)(j-r)\le C+2(D_j-D_r)$。最后一个这样的 $j$ 以后每步至少付 $\delta$。所以 $s-r\le C(1+D_s-D_r)+o(s-r)$。
2. **前进。** 从宽纪录 $r$ 出发。$\lambda_r<\delta$ 时取 $C$ 在 $[r,r+k]$ 上的最大点，$B$ 至少增加 $\eta(s-r)/2$。$\lambda_r\ge\delta$ 时取下一个宽纪录，用第 1 条支付。
3. **比较。** $\max B$ 每步至多增加 $1+\eta$，只在快纪录增加，而快纪录付 $\delta$。与第 2 条合并得 $n-l\le C(1+D_n-D_l)$。

已逐步核对。原页要求 $M_j$ 递减，换成 `drift` 后误差 $\varepsilon(n-l)$ 由 $\eta$ 吸收。只用到一处 $l\ge j_0$ 的宽纪录。

## 二、平坦列的极限（Flat）

**部分已有，其余在写。** 尚缺约 900–1800 行。来源 `large-charge/exponent.md`「一步几乎不降就见到高斯自由场」。

```lean
theorem flat_limit (h : BoundaryState β ν) (hij : i ≠ j) {m : ℕ → ℕ} (hm : StrictMono m)
    (hf : Tendsto (fun n => D ν (m n + 1) - D ν (m n)) atTop (𝓝 0)) :
    IsNewtonian i j ν (fun n => 2^(m n)) ∧ IsWick i j ν (fun n => 2^(m n))
theorem drift (h : BoundaryState β ν) : ∀ ε > 0, ∀ᶠ j in atTop, -ε ≤ D ν (j+1) - D ν j
```

* **已有**（一般 $N$）：`Mesh.Input.of_zero`、`Mesh.Input.extract`（任意格距列的公共场极限）、`AxialProfile` 与 `SharpProfile`（轴谱的上下界）、`AxialProfile.susceptibility_le`、`AxialProfile.le_susceptibility`、`Threshold.boundary_state` 的线性下界和滑动界。
* **正在写**（一般 $N$）：`SpinField/OrderedPhase/Flat/`，已到「相邻两尺度方差之比取极值时谱恰为反平方」（`ContinuumProfile.newton_of_flat`）。XY 全温段也用它，应只留一份。
* **需证：高斯性。** `OrderedPhase/Wick` 的 `Realized.isGaussian` 对一般 $N$ 成立，但定义绑定 $R^{-5/2}$ 单位。平坦列上 $2^{-D}$ 可以趋零，该单位下的极限可能是零场，因此要改用方差单位。需把 `Realized` 抽成只含极限律性质的结构，再由分量压强界、聚簇和反射给出新实例。
* **需证：格点形式。** `IsNewtonian` 是格点上一致的收敛，要由场极限加跨空带差分得到，约 100–200 行。它同时给平坦处的 $g_R\asymp X_R/R^3$。
* `Stiffness/Planar/Cumulant` 的 `vanishingFourth_of_quadratic` 只处理 $X_R\ge cR^2$ 且 $N=2$，不能直接用。

## 三、标签交换（Exchange）

目标是已写出的接口 `Growth.Exchange`，**需证** 1800–3000 行。来源 `large-charge/labelexchange.md` (1)、(4)、(5)。

* **已有**（一般 $N$）：针状定位 `localize_spin`，三分量易面图的单正方向定理 `marked_regular`，四阶行列式引理 `PairMatrix`，都在 `Critical/Charge/`。它们只覆盖空背景和一对标记。
* **需证：** 任意背景标签，包括同点多枚。(4)、(5) 是只依赖 (1) 的有限组合，500–800 行。

一访矩阵的比较不必另证。由 `slide` 取平均即得 $H_{pp}(0)\,G(0,q)\le4\,H_{pq}(0)\,G(0,p)$，代替 `product.md` (6)。

## 四、逐腿界（Envelope）

目标是 `Growth.Reflected` 和下式，**需证** 2300–3500 行。来源 `large-charge/tensorhardy.md` (8)–(10) 及逐腿权递推，`continuity/prediction.md` (6)，`NG/twoplane/envelope.md` (1)、(6)。
$$
 0\le C(P)\le C_n\prod_{\text{普通}}\sqrt{g_{\lfloor d_i/4\rfloor}}\prod_{\text{双荷}}B(d_i),\qquad
 B(d)=\max_{l\le d}(l/d)^\rho b_l ,
$$
$d_i$ 是到最近其他中心的距离。另要：宽纪录 $R$ 处 $g_{tR}\asymp g_R$，$b_{tR}\asymp b_R$，$t$ 在固定紧区间内。

$N=2$ 的 `Dipole/Label` 与 `NearLeg/Label` 用了 Ginibre，只能借结构。`Qualification.fixed_axial_drop` 只有 $N=2$ 且只在 $\beta_\chi$。

## 五、宽纪录处的三点下界（Triple）

**需证** 1500–2600 行。来源 `NG/twoplane/regular.md` (2)，`large-charge/orderhit.md` (3)、(4)。

```lean
theorem triple_lower (h : BoundaryState β ν) (hij : i ≠ j) (C : ℝ) :
    ∃ a > 0, ∃ L : ℕ, ∃ c > 0, ∃ R₀, ∀ R ≥ R₀, IsRecord (double i j ν) (5/2) C R →
      c * R^6 * axial i j ν R * double i j ν R ≤
        ∑ u ∈ shell a L R, ∑ v ∈ shell a L R, triple i j ν 0 u v
```

1. **单链恒等式。** $H_{uv}(x)=8\int P_x\,d\mu_{uv}$，有序二访之差等于六点差，$\int\prod P_{x_i}$ 由交替换色控制。不必建立 $O(N)$ 的球面配对路：给定其余坐标后，前两轴是半径 $r_x$、耦合 $\beta r_xr_y$ 的 XY 图，三式对未归一权都是线性的，取平均即可。可用 `Bridge/Occupation`、`Bridge/Marked/Odd`。$N=2$ 的有序二访式没有找到同形声明，需补。600–1100 行。
2. **四盒差与分格。** 若壳和太小，四盒差给出的六点差与二访的高矩插值矛盾。取奇数 $m$ 使 $m(3-\rho)>3$，即 $m\ge7$，用第四节的 $m+2$ 点界。900–1500 行。

只要 (2)。`regular.md` (1)、(3) 和 `average.md` 不再需要。

## 六、平坦处二荷的增长（Growth）

**需证** 1200–1750 行。适用于所有 $N\ge2$。

```lean
theorem double_of_flat (h : BoundaryState β ν) (hij : i ≠ j) (C : ℝ) : ∃ c > 0, ∀ k : ℕ,
    ∀ m : ℕ → ℕ, StrictMono m → (∀ n, IsRecord (double i j ν) (5/2) C (2^(m n))) →
      IsNewtonian i j ν (fun n => 2^(m n)) → IsWick i j ν (fun n => 2^(m n)) →
        ∀ᶠ n in atTop, c * 2^(-(k:ℝ)) * double i j ν (2^(m n)) ≤ double i j ν (2^(m n + k))
```

$c$ 与 $k$ 无关，所以取 $k$ 使 $\eta k/2\ge1+\log_2(1/c)$ 就得到 `strict.md` (3)。记 $T_R(u,v)=H_{Ru,Rv}(0)/(b_Rg_R)\ge0$。

1. **分别调和。** 对支撑离开原点的 $f,h$，$\iint T_R(u,v)\Delta f(u)h(v)\to0$。把 $f$ 支在 $u_1\ge\delta$ 处。若 $v_1\ge\delta/2$，在 $\delta/4$ 反射，双荷一侧为 $O(b_R)$，磁腿一侧按 Wick 配对，每对都跨面，含 $\Delta f$ 的一对趋零。若 $v_1<\delta/2$，在 $3\delta/4$ 反射，$\Delta f$ 一侧趋零，另一侧由第四节的四中心界控制。论证取自 `orderhit.md`「局部排除自由场」。`integral_negativeLaplace_newton_pair` 已有。
2. **三壳。** $w$ 是径向光滑概率密度，$w_s(u)=s^{-3}w(u/s)$，$M(s,s')$ 是 $T_R$ 对 $w_s\otimes w_{s'}$ 的平均。取 $a=1/(2t-1)$，$b=1-a$，则 $w_t-aw_1-bw_{2t}$ 的牛顿势在内外两侧都为零，故它是紧支函数的 Laplace。所以
$$
 M(t,s)=aM(1,s)+bM(2t,s)+o(1)\ge\frac{M(1,s)}{2t}-o(1),\qquad M(t,t)\ge\frac{M(1,1)}{4t^2}-o(1).
$$
不需要奇点分类、球谐或紧性。
3. **两端。** 第五节给 $M(1,1)\ge c_0$。`Reflected.chain` 给 $M(t,t)\le C\,b_{c'tR}\,g_{tR}/(b_Rg_R)$，而 $g_{tR}/g_R\to1/t$。相除得 $b_{c'tR}\ge(c/t)b_R$，再移去固定倍数 $c'$。

## 七、两尺度的下界（Product）

**需证** 900–1400 行，**$N=3,4$**。来源 `NG/reconnect/product.md` (1)–(3)。

```lean
theorem double_of_wide (h : BoundaryState β ν) (hN : N = 3 ∨ N = 4) (hij : i ≠ j) :
    ∃ δ > 0, ∃ c > 0, ∃ j₀, ∀ r ≥ j₀, ∀ s ≥ r, Wide (double i j ν) r → D ν (s+1) - D ν s < δ →
      c * 4^(-((s:ℝ) - r + D ν s - D ν r)) * double i j ν (2^r) ≤ double i j ν (2^s)
```

1. **半正定。** $L_{uv}=G(u-v)H_{uv}(0)$ 在有限零场图上半正定。两份自旋的前两轴用双角，余下 $N-2$ 轴把两份长度的次序交换，展开系数全非负。500–800 行。
2. **小盒。** $W$ 是 $2^se_1$ 附近的小盒概率，$p$ 是第五节壳上的概率。平坦给 $L(W,W)\le Cb_sg_s^2$。直接保留盒和，$L(p,p)\le Cb_rg_r\,X_r/r^3$。
3. 第三节的比较给 $H_{pW}(0)\ge cb_rg_s$，所以 $L(p,W)\ge cb_rg_s^2$。Cauchy 给
$$
 b_s\ge c\,b_r\,\frac{g_s^2}{g_r\,X_r/r^3}\ge c\,b_r\,\Bigl(\frac rs\Bigr)^2\,4^{-(D_s-D_r)} .
$$

分母两项都用 $g_r\le CX_r/r^3$（`spinTwoPoint_decay`，已有）。$N\ge5$ 时第 1 条没有证明，原页已注明。

## 八、宽纪录任意晚（Wide）

**需证** 900–1300 行。适用于所有 $N\ge2$。

```lean
theorem exists_wide (h : BoundaryState β ν) (hij : i ≠ j) : ∀ n, ∃ j ≥ n, Wide (double i j ν) j
```

若不成立，则 $b_l\le Cl^{-5/2}$ 对全部 $l$ 成立，$B(d)\le Cd^{-5/2}$。

1. 转动盒 $\{-L\le x_1\le R/2,\ |x_2|,|x_3|\le L\}$ 内的自旋，测试 $s_0^is_y^j-s_0^js_y^i$，$y=Re_1$。`Infrared.gibbs_variation`（已有，一般 $N$）给 $g_R\le C\sum_e|\langle A_eA_{0y}\rangle|$，$e$ 遍历盒边界的键。
2. **移动一枚实标签：** $\langle PU_x\rangle\le C\langle PU_{x'}\rangle$，$x,x'$ 相邻，见 `current.md` (2)。于是每项至多 $CH_{0y}(x)$。400–700 行。
3. 第四节给 $H_{0y}(x)\le Cg_{\lfloor R/8\rfloor}\,d_x^{-5/2}$，$d_x\ge R/2$。其余五面在 $L\to\infty$ 时趋零，中间一层求和得
$$
 g_R\le CR^{-1/2}g_{\lfloor R/8\rfloor} .
$$
迭代后 $g$ 快于任何幂衰减，与 `BoundaryState.divergent` 矛盾。

只用 $\rho>2$。

## 九、快纪录的四阶亏损（Deficit）

**需证，约 5–8 万行，$N=3,4$，拆分见[四阶亏损](deficit.md)。** 来源 `NG/positive/active.md`。`finish.md` 严格更长，不取。

```lean
def HasDeficit (i j : Fin N) (ν) : Prop := ∃ η, 0 < η ∧ η < 1/10 ∧ ∀ C : ℝ, ∃ φ : RealTest, IsWindow φ ∧
  ∃ c > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, IsRecord (double i j ν) (1+η) C (2^n) →
    c * (∫ σ, windowField φ i (2^n) σ ^ 2 ∂ν)^2 ≤
      (∫ σ, windowField φ i (2^n) σ ^ 2 ∂ν)^2 - (∫ σ, windowField φ i (2^n) σ ^ 4 ∂ν)/3
```

只收 `active.md` (1) 原文的范围：二进半径，一个非零非负光滑紧支窗 `φ`（可依赖纪录常数 $C$，`windowField φ i R σ` 是 $\sum_x\varphi(x/R)s_x^i$），足够小的固定 $\eta$。题面只用 $\nu=\pi_N$，$\beta=\beta_*$，汇总时只在该态上代入。这一项是**已有候选证明、待译**，不是数学缺口。

与第二节合用即得快纪录上 $\lambda_j\ge\delta$。实际需要的更弱：不存在快纪录列 $R_n\to\infty$ 使 $\lambda\to0$。沿这样的列，每个固定倍率上已有 Wick、牛顿核、$M(1,1)\ge c_0$ 和第六节的增长。

| 部分 | 内容 | 来源（`NG/` 下） | 估计行数 |
| --- | --- | --- | --- |
| 基础 | 格点联合谱锥与高阶差分，顺序观察的鞅，Schatten 范数与矩阵鞅的矩 | `symmetric/chart`，另有 `ward/flux/cone`、`ward/flux/chart` | 0.9–1.6 万 |
| 开关与时钟 | 两个相反方向的开关的正关联，$\operatorname{Cov}(P,Q)\lesssim$ 亏损，单份协方差 $\asymp b_R$，伴随估计，速率预算 | `cascade/switch`、`discovery/tilt/{bounded,clock,thin}`、`spur/lock` | 0.5–0.8 万 |
| 零场静态 | 振幅线性和的矩，方向次高斯，九方向秩计数，逐层合并，起点的低阶界 | `positive/{distant,highpass,rankgraph,branching,power,bulk,orthogonal,remote}`、`slow/start` | 2.3–3.9 万 |
| 粗细分解 | 细格高频增益，镜像分量计数，粗格筛选，回到原坐标 | `slow/{fine,stratum,doublet,exchange,subspace,fold,translate}`、`positive/{polynomial,coarse,prune}` | 3–5 万 |
| 终止输入 | 高阶 $S_4$ 界，短段公共上界 | `slow/{junction,cap}` | 0.6–1 万 |
| 矩阵递进 | 变测度，随机终点，三角截断，低阶插入，共同停止 | `positive/{change,companion,controller,single,insert,creation,phase,ladder,pinch,dominance,seam}`、`slow/{far,triangle}` | 2.5–4 万 |
| 收口 | 对偶比较和单列停止 | `active` (2)–(9) | 0.4–0.6 万 |

* 开关下界要的同侧三点和，由第五节的四盒把双荷限在最左得到（`NG/discovery/front.md` (2)），只多几百行。
* `single`、`companion`、`start`、`junction` 互相引用，核过不循环：筛选事件只用实际后验定义，起点只用筛选概率至少一半，终止处以停止前的低阶界为假设，由停时保证。
* 参数极端但一致，$\eta$ 约为 $10^{-18}$。Lean 中应只用存在量词。
* 顺序观察若改为小步二值报告，可以不建布朗运动，代价是每个恒等式带余项。

### 为什么不能省

设 $X$ 属第一块，$V=\mathbb E[X_f^2\mid\text{振幅}]$，$U\ge0$ 为给定振幅后的条件四阶亏损。$\mathbb EV=1$ 时
$$
 1-\tfrac13\mathbb EX_f^4=\tfrac13\mathbb EU-\operatorname{Var}V .
$$
$N=2$ 没有 $V$ 的涨落，两臂相遇直接给下界。$N=3,4$ 时相遇只给 $\mathbb EU\ge c$，而 W 恰好要求两项相消。以下替代都不够。

* **`NG/discovery/front.md` (1)。** 亏损 $\ge c(Rb_R)^3/\log^{11/2}R$，约 6000–9000 行。$Rb_R$ 可以缓慢趋零，各尺度的亏损可和，得不到幂次。
* **一次观察全部位置再取二阶展开。** 二阶项在小间距发散，量级为 $R$，不是有界常数。
* **观察粗块平均。** 似然含 $-q_xq_y$，破坏振幅的正关联。
* **XY 的路径论证。** 依赖角关联单调，走过的路径不增加剩余响应。`NG/HANDOFF.md` 指出一般球面在此分歧。
* **`FixedCenter/Large/{Wick,Sign,Plane}` 与 `LeeYang`。** 给出方差上界和无零区，没有四阶亏损的下界。

## 十、汇总（Result）

**需证** 150–300 行。

```lean
theorem strict_of_deficit (h : BoundaryState β ν) (hN : N = 3 ∨ N = 4) (hij : i ≠ j)
    (hd : HasDeficit i j ν) : ∃ ε > 0, ∃ C > 0, ∀ R : ℕ, 0 < R →
      susceptibility ν R ≤ C * (R:ℝ)^(2-ε) ∧
      ∀ a : Fin 3, spinTwoPoint ν (Pi.single a (R:ℤ)) ≤ C * (R:ℝ)^(-1-ε)
```

第一节给 $X_{2^n}\le C2^{(2-\epsilon)n}$，`susceptibility_mono` 补齐中间半径，`spinTwoPoint_decay` 给各轴。取 `Threshold.state_at_star` 即为目标。

## 分工与次序

| 模块 | 行数 | 依赖 | 分量 |
| --- | --- | --- | --- |
| 一 Merge | 350–500 | 无 | 无关 |
| 二 Flat | 900–1800 | `OrderedPhase/Flat` | $N\ge2$ |
| 三 Exchange | 1800–3000 | 无 | $N\ge2$ |
| 四 Envelope | 2300–3500 | 三 | $N\ge2$ |
| 五 Triple | 1500–2600 | 三、四 | $N\ge2$ |
| 六 Growth | 1200–1750 | 二、四、五的接口 | $N\ge2$ |
| 七 Product | 900–1400 | 二、三、四、五的接口 | $N=3,4$ |
| 八 Wide | 900–1300 | 四的接口 | $N\ge2$ |
| 九 Deficit | 5–8 万 | 五的同侧形式 | $N=3,4$ |
| 十 Result | 150–300 | 全部 | $N=3,4$ |

条件定理的关键路径是三、四、五、六。第一、二节和第七节第 1 条、第八节第 2 条现在就能独立开工。完整定理的关键路径在第九节内部：谱锥、振幅矩、逐层合并、细格增益、镜像计数、终止输入、共同停止。

## 存疑之处

* **第九节全部。** 题源各页都标「待复核」。最险的三处是 `slow/doublet.md` (5)（三枚以上镜像分量的负幂）、`slow/far.md` (4) 与终止行（随机选列加连续停时）、`positive/rankgraph.md` (1)（秩余量只有 $1/200$，原证靠枚举约四千个分割，不能用 `native_decide`）。未逐行核验的叶子还有 `slow/fold.md` (13) 和 `positive/branching.md` 的合计。
* **第二节的高斯性。** 平坦列上振幅可以趋零，带号测试的局部偶矩须在方差单位重做。
* **第三节的背景。** 同点多标签与 $N=3$、$N\ge4$ 要统一处理，现有局部核只覆盖空背景。
* **第六、七、八节。** 是本页对原页的改写，只在纸面核过，动手前应先写成接口。
* **题源的措辞。** `tensor/apply.md` 以 W 为全局假设，`strict.md` 只在子列上引用。改用第六节后，Wick 性只在该列上使用，此问题消失。
* **谱锥。** `ward/flux/cone.md` 写的是 XY 与 Ising 自由态，对一般 $N$ 只声明证明可搬，需补核。

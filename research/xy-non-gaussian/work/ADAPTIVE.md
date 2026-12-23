# 前缀之后自选集上的时间：大奇数阶路线

**推导草稿，待复核。** 每个不等式标出库中来源（文件:名字），没有来源的标 **新**。若一步不成立，在该处写明。本页不用新假设修补。

## 0 记号与单位

s = 2^v 为 Selected 尺度（hF、hW 下），N = s³，g_l = Threshold.axial ν l，b_l = Qualification.amplitude ν l = √Charge.axial ν l，m_l = l³b_l，X_l = boxSum ν l。Medium 的单位是 volume = N，unit = g_s，time = b_s（Order/State:medium）。mark φ = φ/(N b_s)，spot κ = κ/(N² g_s)。

只用以下事实；g/b 无界，不用 q 的正则性。

- (U1) b_l ≤ C b_s (s/l)^ρ，1 ≤ l ≤ s，5/2 − 3η/2 < ρ < 3。来源：Qualification/Free:free（第二项）配 Threshold/Outer:arm_steps（需 hF、hW），在 (1+η)-纪录即 Selected 尺度上一致成立。
- (U2) g 单调：Threshold/Axis:axial_antitone。
- (U3) 固定倍率下降：Qualification/Drop/Result:fixed_axial_drop，迭代得 g_s ≤ C (l/s)^c g_l，c > 0。
- (U4) 盒密度：Threshold/Comparison:axial_lower（5/6-纪录，Long/Profile/Ratio:Selected.weak）给 c X_s/s³ ≤ g_s；X 单调给 X_l/l³ ≤ C (s/l)³ g_s。
- (U5) 二荷随距离不增：NearLeg/Mirror/Square:charge，故 b_l ≤ b_ς（l ≥ ς）。
- (U6) **新** b_l² ≤ 2g_l²：对 (x/y)² 用 Relative/Weak/State:plain 剥掉一枚 x，在有限自由盒中成立，再取自由极限。

单位规则：每个界写成 b_s、g_s 的幂，乘以 s/ς、s/l 的多项式。唯一的绝对因子 g_s/b_s 只在 §7 出现，它至多 1/b_s ≤ C s^ρ（U1 取 l = 1）。

## 1 目标与归约

Order/Followed:Central 需要三条 Calm（Order/Start）：middle（spot κ → raw f）、ahead（source → raw f）、behind（raw f → source）。

(★) 自选集估计。对 Seen B（Order/Compare），B r 在半径 ρ 的球内，L = l ++ [w] 或 L = l（可为 []）。若 mass σ L (fun u r => size (B r) * leg τ u r) q ≤ δ，则 part σ L (mark φ) τ B q ≤ ε(δ) + o(1)，其中 ε(δ) → 0，o(1) 沿超滤子趋于 0。

- Calm.fixed：在 (★) 中取常值 B ≡ T。
- Calm.faded：fade ≤ δ·（不加权的读数）+ C·（drop > δ 的集合上的标记）。drop ≤ C 由 Order/Drift:lost_le 和 Order/Start:Flat.loss_bounded 给出。集合 {drop > δ} 是 Seen 的（连续性见 Order/Drift:continuous_one、continuous_two），其 size ≤ δ⁻¹ lost r。lost 对 r 反单调（Order/Drift:lost_anti），所以前缀的 lost 不超过完整桥的 lost（**新**小引理，用 Order/Final:final_mono）。完整桥的期望趋于 0（Order/Loss:source_lost）。

## 2 线性化与分层

对奇数 m，T ≤ ε + T^m/ε^{m−1}（逐点）。

分层：ς_k = ⌈d s 2^{−k}⌉，k = 0..K，ς_K = 1。**新**：窗口好点定义为

  G_ς(r) = {x : Σ_{z∈Q_ς(x)} response_r(x,z) ≥ ½ Σ_{z∈Q_ς(x)} response_q(x,z)}，

其中 Q_ς(x) 是 x 周围 ς/2 ≤ |z−x| ≤ ς 的环。令 A_0 = A∩G_{ς_0}，A_k = A∩G_{ς_k} 去掉前面各层，Z = A 去掉全部各层。于是 A_k ⊆ B_{ς_{k−1}}，Z ⊆ B_1，其中 B 为 G 的补集。前缀的坏集包含在完整路径的坏集内（Bridge/Graph:response_mono）。第 k 层的分离尺度取 l_k = s(ς_k/s)^θ，θ < c/(4ρ)。

## 3 分离元组：在弱腿交换

续段的奇数阶：∫∏T_{x_j} dlaw^r(u→t) 不超过对全部分拆求和的 √r_u √r_t Π r_x · read_r(source X Y u t)。**新**：Bridge/Marked/Odd:odd 推广到标记与终点处半径 ≤ 1 的情形，半径因子保留。

交换用 Bridge/Chain/Adaptive/Price:split_price（已有）：a·read(source X Y u t)·U ≤ overhead m·(C₁V + K)·H。各量如下。

- U = g_ς。pad 取 f x ∈ Q_ς(x)，使 pair_r(x, f x) ≥ c g_ς（窗口好点的平均论证，**新**）。pad 下界用 Relative/Weak/Pad:pad_lower 的任意常数 c 版本（**新**）。
- localPair ≤ U：Relative/Finite/Interior:pair_full 配 NearLeg/Mirror/Square:magnetic。
- localVisit ≤ VU：上界由 Relative/Finite/Interior:visit_full 给出。x = y = z 时用 (U6)：b_ς² ≤ √2 b_ς g_ς。一腿近一腿远时用 NearLeg/Window/Induction:control：≤ Z·boxDensity(l)·width(ς)。两腿都远时同理。故 V = C(w_ς + w_l·X_l/(l³ g_ς))，其中 w = NearLeg/Dyadic:width，由 (U1) 有 w_l ≤ C(s/l)^ρ b_s。
- C₁ = sup read_r(source X Y z t)，先由 Relative/Finite/Interior:strong 换成 corr，再由 Relative/Weak/Full:center 得 ≤ C V_l^{m−1} g_{l/D}，其中 V_l = 72 b_{l/4D}。
- K = sup read_r(source X Y (f z) t) ≤ corr ≤ C V_l^{m−1}(V_l g_ς + w_ς·X_{l/D}/(l/D)³)（**新**，M4）。证明是在全格中对近外腿 f z 再用一次 split_price：首表用 Full.center 和 Full.auxiliary，近腿三点用 control。
- H = Σ_{z∈X} a pair_r(z,u) + V⁻¹ Σ_{x,y∈X} a visit_r(x;u,f y)。

单位：用 (U5) 的 b_l ≤ b_ς，
P := (C₁V+K)/U ≲ b_l^{m−1}(b_ς g_l/g_ς + b_l)·poly，Q := (C₁ + K/V)/U ≲ b_l^{m−1}·poly。没有 g/b 的绝对因子。✓

对好中心，半径因子有下界：pair_r(x, f x) ≥ c g_ς 而 response_r ≤ g_ς，故 r_x ≥ c²。于是 a pair_r(z,u) ≤ C response_r(u,z)。

## 4 近腿项 x = y

在损伤图里，对窗口好点用同号三角 Relative/Column/Average:triangle，再对 z ∈ Q_ς(x) 求和：

  visit_r(x;u,fx)·Σ_z pair_r(x,z) ≤ g_ς Σ_z visit_r(x;u,z) + (Σ_z visit_r(x;fx,z))·pair_r(x,u)。

- 分母 ≥ ½ Σ_z response_q(x,z) ≥ c·ς³ boxDensity(ς)，用窗口好点和 Relative/Finite/Interior:Pristine。
- Σ_z visit(x;fx,z) ≤ 全格 ≤ C w_ς ς³ boxDensity(ς)，用 control 和 Relative/Column/Shell:shell_sum（**新**组装）。
- 第二项因此是 w_ς·pair_r(x,u)，单位为 b × pair。✓
- 第一项回到起点后，是终点附近 Q_ς 内的时间乘以 g_ς/(ς³ boxDensity(ς)) ≤ ς⁻³（U2）。终点附近的时间由 Relative/Finite/Result:powers（近胞，终点在胞内）加 Hölder 处理前缀时钟，≲ m_ς·row（**新**组装）。合起来 ≲ w_ς·row。✓

这里不能改用直接配对：visit_r(x;u,fx) ≤ 2g_ς pair_r(x,u) 会多出 g_ς/b_ς，无界。

## 5 回到起点与计数

- 前缀积分。walk 到 u 后接 response_r(u,z) 恰为 load σ L (single z)（Order/Total:load）。接 pairResponse 是多一枚标记的 load（Order/Load:beat，Order/Medium:cross_single）。有序读数不超过时钟积：Order/Final:final_order、Order/Adapt:walk_tally。
- 对 z ∈ D 求和的 load 有界：从 powers（k 次矩、任意起点、Pristine 面板，Relative/Finite/Result:powers）加时钟的 Hölder 得到（**新**组装；不引用 Way.bounded，以免循环）。x ≠ y 的 visit 和 ≲ m_s：用 powers k = 1 加 Hölder。
- 计数（**新**，同 Relative/Grid/Price:sum_price）。每个价只用到元组的至多两个坐标，其余坐标各有 ≤ n 种选择。
- 第 k 层的相对贡献 ≲ (n/N)^{m−1}(b_l/b_s)^{m−1}[(b_ς/b_s)(g_l/g_ς) + b_l/b_s]·poly + (n/N)^{m−2}(b_l/b_s)^{m−1}·poly。Markov 之后 n/N ≤ (ς_{k−1}/s)^{c/2}（§6）。用 (U1)、(U3)，总体 ≲ (ς/s)^{c(m−1)/2 − θρm − ρ − O(1)}。取 m > 1 + 8ρ/c 时各层几何求和。✓
- Markov 余项：E[1{|A_k| > n}(T^+)^m]。先在续段律上用 Cauchy–Schwarz，再在前缀上用 Cauchy–Schwarz，得 ≤ (E|B|/n)^{1/2}·‖T_D‖_{2m}^m。✓
- 第 0 层的体积直接取 (★) 的假设 δ。

## 6 坏点体积（**新**）

有限图不等式（interior/adaptive.md (2)）：

  2(F_wb F_xv − ∫F^r_xv dμ_wb) ≤ F_wx F_bv + F_wv F_bx。

来源：对 w/b 与 x/v 用 Relative/Weak/State:ginibre；两张四标签读数用 Bridge/Chain/Signed:follow 按指定链展开；另一配对用 response_mono 放大。对 b ∈ τ、x ∈ D、z ∈ Q_ς(x) 求和再用 Markov，得

  E|B_ς| ≤ (C/(ς³ boxDensity ς))·row·X_s·ς³ 。

除以 row·N，由 (U4) 得 ≤ C g_s/g_ς，由 (U3) 得 ≤ C(ς/s)^c。带时钟时 |B| ≤ N，Cauchy–Schwarz 只损失一个平方根。✓

## 7 最后一层 Z（无偶极）

先用 J.inv 把弱腿 u 变成正普通标签，再用 State.plain 剥掉它：

  a·read_r(source X Y u t) ≤ 2Σ_{x∈X} r_x a pair_r(x,u)·C₁，

其中 r_x 来自 §3 中 odd 推广保留的半径因子，且 r_x a pair_r(x,u) ≤ √r_x response_r(u,x)。

单位：(n/N)^{m−1}(b_l/b_s)^{m−1}·g_l/b_s。这里 g_l/b_s ≤ C s^ρ（U1），n/N ≤ C s^{−c/2}（§6，ς = 1）。取 l = s^{1−θ'}，总体为 s^{−c(m−1)/2 + θ'ρ(m−1) + ρ}，趋于 0。✓ 这是唯一出现 g/b 的地方，由多项式小的体积吸收。

## 8 碰撞（未分离元组）：库中缺

逐点有 (T_A^+)^m ≤ 分离部分 + C_m (T_D)^{m−1}(max_c T_{c*} + T_{B(t,l)})，c 为边长 l 的格胞。前缀截断后，续段时间不超过完整路径时间，这一部分不再自适应。但需要 **新（大）** 结论 (S)：

(S) 设 Pristine 块 D 的尺度为 j+i，E ⊆ D 为任一边长 2^i 的格胞，起点 a 任意，p ≥ 1，则
  Σ_{b∈D} total_{a→b}((stay E/duration i)^p) ≤ C_p·(X_{2^{i+j}}/X_{2^i})·Σ_{y∈E*} response(a,y)，
其中 C_p 与 j 无关。

这就是 interiorbox/sparse.md (2)。库中 Relative/Finite/Result:powers 的常数为 C·2^{3jk}（来自 T_Y ≤ T_D），对小胞没有增益；Relative/Finite/Far:far 只有一次矩。

有 (S) 时，Σ_c E[(T_c/m_s)^p] ≲ (s/l)³(l/s)^{(3−ρ)p}（U1、U4），p > 3/(3−ρ) 时趋于 0；再用 Hölder 得碰撞 ≲ (l/s)^{c'}。✓ Calm.fixed 也只需要 (S)：固定集加前缀时钟，用 Hölder。

## 9 behind（终点为弱顶点）：未完成

终点 a 的弱性不能用全格界：row(a) 与全格行和之比无界，这和 g/b 是同一类问题。首表必须在 a 处再交换一次。首表含正普通标签 z 和负 a，不是 source 型，需要：

- 新的交换代数（State.leg）；
- 带四个普通标签的全格界（NearLeg/Label 的 Level，n = 4）；
- 两次弱腿价的乘积由 State.ginibre 上界为四标签读数，再用 follow 展开。

这一节的单位检查没有逐项完成，我不声称它成立。

## 10 模块

M1–M8 互相独立，只依赖已提交的库；M9 汇总；M10 为 behind，未定。

- M1 Adaptive/Square：theorem charge_axial_le (hν) (r : ℕ) : Charge.axial ν r ≤ 2 * Threshold.axial ν r ^ 2。
- M2 Adaptive/Odd：Marked.odd 的半径 ≤ 1 版（下面的 odd_radii）。
- M3 Adaptive/Pad：pad_lower 的常数 c 版（pad_lower_ratio）。
- M4 Adaptive/Auxiliary：全格短辅助偶极界（auxiliary_short）。
- M5 Adaptive/Window：损伤图近腿三角（near_visit）与全格局部三点行和（local_row）。
- M6 Adaptive/Volume：损失不等式（loss_pair）与坏点体积。
- M7 Adaptive/Sparse：(S)（sparse_cell）。
- M8 Adaptive/Count：元组计数（sum_tuples）。
- M9 Adaptive/Result：(★) 与 middle、ahead 两条 Calm。
- M10 Adaptive/Behind：§9。

各条精确陈述见下方代码块，已作为 Prop 在库上编译通过。

```lean
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked
open Filter MeasureTheory Occupation Sector Arm
open StatisticalMechanics.PhaseDiagram XY XY.Current
/-- M2 -/
def OddRadii : Prop :=
  ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E) {q : I → ℝ},
    0 ≤ q → q ≤ 1 → ∀ (a b : I) (w : List I), Odd w.length → ∀ {B : ℝ}, 0 ≤ B →
    (∀ X Y : List I, w.Perm (X++Y) → X.length = Y.length+1 →
      Real.sqrt (q a) * Real.sqrt (q b) * ((X++Y).map q).prod *
        XY.fourier g.charge (g.weaken q) ((labels X / labels Y)^2 / (evaluation a * evaluation b)) ≤ B) →
    (∫ u, (w.map fun x => time x u).prod ∂law g q a b) ≤ B
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak
/-- M3 -/
def PadRatio : Prop :=
  ∀ (c : ℝ), 0 < c → c ≤ 1 → ∀ m : ℕ, ∃ δ : ℝ, 0 < δ ∧
    ∀ {J : State} {f : Site → Site} {X : List Site} {U : ℝ}, 0 < U → X.Nodup → X.length ≤ m →
      (∀ z ∈ X, c * U ≤ J.pair z (f z)) → (∀ z ∈ X, ∀ y ∈ X, J.pair z (f y) ≤ U) →
      (∀ z ∈ X, ∀ y ∈ X, z ≠ y → J.pair z y ≤ U) →
      (∀ z ∈ X, ∀ y ∈ X, z ≠ y → J.pair (f z) (f y) ≤ δ * U) →
      (c * U / 4)^X.length ≤ J.read (pad f X)
/-- M5a -/
def NearVisit : Prop :=
  ∀ (J : State) (x u v : Site) (Q : Finset Site) {A W : ℝ}, J.pair x v ≤ A →
    ∑ z ∈ Q, J.visit x v z ≤ W →
    (∑ z ∈ Q, J.pair x z) * J.visit x u v ≤ A * ∑ z ∈ Q, J.visit x u z + W * J.pair x u
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive
open MeasureTheory Filter Bridge Threshold Qualification
open scoped ENNReal Topology
variable (ν : ProbabilityMeasure (SpinConfiguration 2))
/-- M1 -/
def ChargeSquare : Prop := IsFreeBoundaryState betaChi ν → ∀ r : ℕ, Charge.axial ν r ≤ 2 * axial ν r ^ 2
/-- M4 -/
def AuxiliaryShort (ρ : ℝ) (m : ℕ) : Prop :=
  ∃ (D : ℕ) (C : ℝ), 0 < D ∧ 0 < C ∧ ∀ (r i : ℕ) (X Y : List Site) (z t e : Site),
    Relative.Weak.Spaced (X++Y) t (D*r) r → X.length + Y.length = m → X.length = Y.length + 1 →
    z ∈ X → (2:ℝ)^i ≤ ‖e‖ → ‖e‖ ≤ 2*(2:ℝ)^i → 4*2^i ≤ r →
      Dipole.corr ν (Relative.Weak.source X Y (z+e) t) ≤
        C * (72 * amplitude ν (r/4))^(m-1) *
          (72 * amplitude ν (r/4) * axial ν (2^i) + NearLeg.width ν ρ i * boxDensity ν r)
/-- M5b -/
def LocalRow (ρ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (i : ℕ) (x v : Site), (2:ℝ)^i ≤ ‖v - x‖ → ‖v - x‖ ≤ 2*(2:ℝ)^i →
    ∑ z ∈ (box (2*2^i)).image (x + ·), Bridge.fourPoint ν x x v z ≤
      C * NearLeg.width ν ρ i * ((2:ℝ)^i)^3 * boxDensity ν (2^i)
/-- M6 -/
def LossPair : Prop :=
  ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E) {q : I → ℝ},
    0 ≤ q → q ≤ 1 → ∀ w b x v : I,
    2 * (response g q w b * response g q x v - ∫ t, response g (t 0) x v ∂Marked.law g q w b) ≤
      response g q w x * response g q b v + response g q w v * response g q b x
/-- M7 -/
def SparseCell (ρ : ℝ) (k : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {Λ : Finset Site} {q : ↥Λ → ℝ} {D E : Finset ↥Λ} {o o' : Site} {i j : ℕ},
    (0:Site) ∈ Λ → 0 ≤ q → q ≤ 1 → Relative.Pristine ν q D → Relative.points D = Relative.block o (j+i) →
    Relative.points E = Relative.block o' i → E ⊆ D → ∀ a : ↥Λ,
      (∑ b ∈ D, Marked.total (freeGraph betaChi_pos.le Λ) q a b
        (fun r => ENNReal.ofReal (Marked.unitTime E (Relative.duration ν ρ i) r ^ k))) ≤
      ENNReal.ofReal (C * (boxSum ν (2^(j+i)) / boxSum ν (2^i)) *
        ∑ y ∈ D.filter (fun y => ∃ x ∈ E, dist y.val x.val ≤ 4 * (2:ℝ)^i),
          response (freeGraph betaChi_pos.le Λ) q a y)
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open MeasureTheory Filter Bridge Bridge.Chain Threshold
open State (Window Arrival)
open scoped ENNReal Topology

/-- M9a: the estimate (★) for sets chosen after the prefix. -/
def Chosen {ι : Type*} (𝒰 : Filter ι) (M : ι → Medium) (ρ : ℝ) (σ τ : ∀ i, (M i).I → ℝ≥0∞) : Prop :=
  ∀ l φ, Windows l ρ → Window φ ρ → ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ ∀ᶠ i in 𝒰,
    ∀ B : ((M i).I → ℝ) → Set (M i).I, Seen B → (∀ r, ∀ y ∈ B r, ‖(M i).place y‖ ≤ ρ) →
    mass (M i).graph (σ i) (l.map (M i).mark)
      (fun u r => (M i).size (B r) * leg (M i).graph (τ i) u r) (M i).q ≤ δ →
    part (M i).graph (σ i) (l.map (M i).mark) ((M i).mark φ) (τ i) B (M i).q ≤ ε

/-- M9b: (★) gives Calm. -/
def ChosenCalm : Prop :=
  ∀ {ν : ProbabilityMeasure (SpinConfiguration 2)} {η p C ρ : ℝ} {v : ℕ → ℕ} {S : ℕ → Arrival}
    {M : ℕ} {𝒰 : Filter ℕ} (hν : IsFreeBoundaryState betaChi ν) (hS : ∀ i, (S i).Ready M (v i))
    (σ τ : ∀ i, (media hν v S fun i => (hS i).intact.nonneg) i |>.I → ℝ≥0∞),
    Harmonic.Limit.Joint ν η atTop v → 0 ≤ η → 𝒰 ≤ atTop → ρ < 16 → 0 ≤ C →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in 𝒰, (S i).Small ν p (v i) ε) →
    (∀ᶠ i in 𝒰, NearLeg.width ν p (v i) ≤ C * Qualification.amplitude ν (2^(v i))) →
    Chosen 𝒰 (media hν v S fun i => (hS i).intact.nonneg) ρ σ τ →
    Calm 𝒰 (media hν v S fun i => (hS i).intact.nonneg) ρ σ τ

/-- M9c: (★) for the local start and for the active vertex, with a local end. -/
def ChosenMiddleAhead : Prop :=
  ∀ {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Critical.Spacing → SpinConfiguration 2 → Field 2}
    {η ρ : ℝ} {v : ℕ → ℕ} {S : ℕ → Arrival} {M : ℕ} {𝒰 : Filter ℕ}
    (hν : IsFreeBoundaryState betaChi ν), IsNormalized ν F → VanishingFourth ν F → 0 < η → η < 1/8 →
    Harmonic.Limit.Joint ν η atTop v → 𝒰 ≤ atTop → ∀ hS : ∀ i, (S i).Ready M (v i),
    16 ≤ M → ρ < 16 → (∀ i, Relative.Pristine ν (S i).q ((S i).panel (v i))) →
    (∀ κ f, Window κ ρ → Window f ρ → Chosen 𝒰 (media hν v S fun i => (hS i).intact.nonneg) ρ
      (fun i => ((media hν v S fun i => (hS i).intact.nonneg) i).spot κ)
      (fun i => ((media hν v S fun i => (hS i).intact.nonneg) i).raw f)) ∧
    (∀ f, Window f ρ → Chosen 𝒰 (media hν v S fun i => (hS i).intact.nonneg) ρ
      (source hν v S fun i => (hS i).intact.nonneg)
      (fun i => ((media hν v S fun i => (hS i).intact.nonneg) i).raw f))
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative
open scoped Classical
/-- M8: two distinguished labels. -/
def SumPairs : Prop :=
  ∀ (B : Finset Site) (p : Site → Site → ℝ) (m : ℕ),
    ∑ t : Fin (m+2) → ↥B, ∑ i, ∑ j ∈ Finset.univ.erase i, p (t i).val (t j).val =
      ((m:ℝ)+2) * ((m:ℝ)+1) * (B.card:ℝ)^m * ∑ x ∈ B, ∑ y ∈ B, p x y
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative
```

说明：

- M7 的 ρ 取 7/4 ≤ ρ < 3（sparse.md 不假设 W 的那套尺度）；常数必须与 j 无关，这正是它的内容。
- M2 中二荷标签的半径因子取 q x，端点取 √q。
- M4 由全格中的 split_price 得到；全格读数用有限盒逼近（Bridge/Chain/Lattice/Reading）。
- M9b 需要 Order/Loss:source_lost 的假设（Small、width ≤ C·amplitude），M9c 需要 hF、hW（U1）。
- behind（M10）没有给出陈述，见 §9。

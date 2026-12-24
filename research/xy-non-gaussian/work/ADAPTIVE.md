# 前缀之后自选集上的时间：大奇数阶路线

**§1–§9 已在 Lean 中证完**，结论是 Long/Cone/Calm/Result:ways_state。§2–§8 保留推导时的写法，实现与它不同的地方列在 §10；§9 按实现重写。每个不等式标出库中来源（文件:名字），推导时没有来源的标 **新**。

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

## 8 碰撞（未分离元组）

逐点有 (T_A^+)^m ≤ 分离部分 + C_m (T_D)^{m−1}(max_c T_{c*} + T_{B(t,l)})，c 为边长 l 的格胞。续段时间 lapse r y ≤ q y − (终半径) y，后者只依赖完整路径的终半径，所以碰撞部分是 Order/Total:final 的读数，不再自适应。由 Order/Final:final_order 换成完整路径上时钟积乘以该函数。

所需的小胞高阶矩已有：Bridge/Chain/Adaptive/Sparse:sparse。对任意 K 有 m ≥ K，2 ≤ m，3 < (3−ρ)m，使得对任意起点、Pristine 块中的终点和任意格胞，stay 的 m 阶矩 ≤ C·scale ν ρ m i'·Σ_{x∈胞} response(a,x)，C 与深度无关，对 0 ≤ q ≤ 1 成立。对胞求和后，再用 Hölder 和 powers 处理 T_D 与时钟，得碰撞 ≲ (l/s)^{c'}。✓

Calm.fixed：在 (★) 中取常值 B ≡ T。

## 9 behind（终点为弱顶点）

终点 a 不是本地点，σ = raw f，τ = source = row⁻¹·1_a。整条路径上的读数（负载、时钟、碰撞、坏点体积）都用 Order/Total:final_reverse 反向，成为从 a 到面板的读数，与 ahead 相同。只有分离元组的价要在 a 处重新估计。

**轻点**（Calm/Light:light）。对 w > 0，球内的点 x 称为轻点，如果在未损伤的半径 q 中

- response_q(a,x) ≤ w·row/N，
- Σ_{z∈面板} pairResponse_q(a,z,x) ≤ w·b_s·row。

**轻点元组的价**。读数对半径单调（Adaptive/Far:read_mono），所以 C₁ 和 K 可以在 q 中估计，与前缀无关。在 q 中对腿 a 再交换一次（Adaptive/Rear:rear），只需要两个量：√q_a·pair_q(x,a) ≤ H 和 √q_a·visit_q(x;a,tip) ≤ 72 b_{l/4}·H，tip 是 x 在轴上距离 l 的平移。第二个量由同号三角在 x 周围的环上求和得到（Adaptive/Lamp:lamp），它把 visit 换成 a 的腿和 a 的平均标记。对轻点，H = K (s/l)^6·w·row/N（Calm/Light:light_lit）。结果是本地终点的价乘以

  C(72 b_{l/4}/g_l + 1)·H/g_l ≤ C'(s/l)^9·w·row/(N g_s)

（Adaptive/Distant:priced_far，Calm/Light:distance_le）。raw f 的流入 ≤ C N² g_s，乘以 row⁻¹ 和上面的因子后得 C''w (s/l)^9 N，与本地终点的总量只差多项式因子，由大的 m 吸收。没有 g/b 的绝对因子：b ≤ √2 g 只用在有利的方向。于是轻点上的 (★) 成立（Calm/Return:settle_far）。

**其余的点**（Calm/Dark）。球内不是轻点的集合 T 在路径之前固定，且 size T ≤ K/w（size_dark）。令 ψ = 1_T·mark φ。part 不超过反向路径上的 final(tally L·lag ψ)，再逐点用

  tally L·lag ψ ≤ Q·lag ψ + Q⁻¹·(tally L)²·lag (mark φ)。

第二项有界。第一项是从 a 出发的一枚标记，由 ahead 的 (★)（l = []，常值集合）得 ≤ Q(ε' + C(ε')·size T·F)，其中 f ≤ F。选取顺序是 ε → Q → ε' → C(ε') → w → 轻点估计的常数 → δ 和 v₀。

## 10 模块

主要定理：Long/Cone/Calm/Result:ways_state 给出 Local/Result:Ways 的三条 Calm，取 ρ = 9，公理只有 propext、Classical.choice、Quot.sound。

实现与 §2–§8 的不同：

- 层用二进尺度 2^{v−t}。好点要求环和轴窗口都保留一半质量（Calm/Place:sound）；pad 取轴上的两个邻点之一（Adaptive/Axis）。
- 第一层 t = a 用 δ 付费，其余各层和最后一层用坏点体积付费，对 t 几何求和。
- 标记数是 m + 2，为奇数。指数由 Calm/Decay:Tuned 统一选取：先有碰撞的 β 和坏点体积的 γ，再取分离比 T、m、α、κ。
- 层的估计对任意终点权重陈述，所需输入合成 Calm/Stack:Terminal；本地终点和弱顶点各验证一次。
- odd_lapse 用续段时间 lapse q x u = max 0 (q x − u 0 x)。从半径 1 起算的 time 在 q x < 1 时多出 (1 − q x)，原陈述不成立。

| 部分 | 模块 |
| --- | --- |
| §3 交换与价 | Adaptive：Square、Later、Pad、Auxiliary、Lapse、Receive、Damage、Separate、Tuple、Cost、Layer |
| §4 近腿项 | Adaptive：Window、Convert、Owed、Response |
| §5 计数与读数 | Adaptive：Count；Calm：Tariff、Whole、Tide |
| §6 坏点体积 | Adaptive：Good、Axis、AxisMean、VolumeMean；Calm：Volume、Coarse、Place、Shed |
| §7 最后一层 | Adaptive：Plain；Calm：Bare、Bed |
| §8 碰撞 | Adaptive：Sparse；Calm：Linear、Piece、Young、Moment、Collide、Cleave |
| 一层与求和 | Calm：Apart、Stop、Pay、Stage、Rung、Decay、Stack、Settle |
| 本地终点 | Calm：Near（settle）、Ahead（chosen_local） |
| §9 弱顶点 | Adaptive：Ends、Rear、Far、Distant、Lamp；Calm：Light、Return、Dark |
| Calm | Calm：Chosen、Quiet、Middle、Result |

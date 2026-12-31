# 目标与覆盖

[当前四项题面](#当前四项题面) · [长柱接续入口](cylinder.md#接续入口) · [原批次覆盖](#四题已证范围)

## 相图原声明

[题面](../input/README.md) 固定在 `d3cdaee229583306ac75e770a8e69e985bf5b0c7`。原命名空间为 `QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram`，声明指纹为 `f2f90959dd2fe451`。$N=1,2$ 的完整特例分别见 [ScalarDiagram](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/ScalarDiagram.lean) 的 `phase_diagram_one` 和 [PlanarDiagram](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/PlanarDiagram.lean) 的 `phase_diagram_two`。所有正整数 $N$ 的分类、连续性和临界零磁化都已证明。对 $N\ge3$，只余正磁化集向上封闭，见 [ContinuousDiagram](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/ContinuousDiagram.lean) 的 `phase_diagram_iff_no_reentry_of_two_le`。

```lean
theorem phase_diagram (N : ℕ+) :
    0 < criticalBeta N ∧
    ContinuousOn (spontaneousMagnetization N) (Set.Ioi 0) ∧
    ∀ β : ℝ, 0 < β →
      spontaneousMagnetization N β ∈ Set.Icc (0 : ℝ) 1 ∧
      (0 < spontaneousMagnetization N β ↔ criticalBeta N < β) ∧
      ∃ phase : MagnetizationSphere N β → ProbabilityMeasure (SpinConfiguration N),
        ClassifiesPhases β phase
```

## 四题已证范围

| 原声明 | 已核覆盖 | 尚未覆盖 |
| --- | --- | --- |
| `exists_unique_critical_free_state` | $1\le N\le4$ 完整。[Result](../../../ONModel3D/StatisticalMechanics/FixedCenter/Result.lean) 证明固定原点的普通自由立方盒沿全部整数半径收敛到平移及内部正交不变的参考律。$N=1,2$ 另有全体非负逆温度的自由极限。任意 $N$ 的自由全列极限至多一个，至少一条子列收敛到 Gibbs 态。[中心面判据](../../../ONModel3D/StatisticalMechanics/CenterPlane/Result.lean)把临界参考律的识别归约到一张固定中心坐标面。[自由柱平方输运](../../critical-state/work/STATE.md#自由柱的平方输运)给出另一项充分判据，所需上界待证。 | $N\ge5$ 时固定原点全部整数半径的存在性。 |
| `exists_unique_critical_gibbs_state` | $N=1$ 完整。任意 $N$ 都有平移及内部正交不变的临界 Gibbs 态。$N\ge2$ 的临界平移不变 Gibbs 态唯一且在全体 Gibbs 态中纯。$N\le4$ 的 `FixedCenter.critical_stationary_unique` 以已取得的自由极限为比较态。[六面估计](../../critical-state/work/STATE.md#六面相对熵与任意两条周期) 已将临界唯一性扩展到任意两条独立格周期。任意两临界 Gibbs 态的盒相对熵一致为 $o(L^2)$。正逆温度下两相邻层的联合律确定全律。[有限方向观测](../../critical-state/work/STATE.md#有限方向观测与整格恢复) 有对所有原态通用的整格恢复核。 | $N\ge2$ 时仍需覆盖没有平移不变假设的所有临界 Gibbs 态。 |
| `phase_diagram` | 任意 $N$ 有 $1/1000\le β_c(N)\le (1.517281/6) N<0.2529N$，见 [Result](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/Walk/Result.lean)。$N\ge2$ 有 $N/(6-N/(N+2))<\beta_*\le β_c(N)$，$N=2$ 有 $4/11<\beta_\chi=\beta_*$，见[周期磁化率与有序集边界](STATE.md#周期磁化率与有序集边界)。充分低温下有序，且 $β\to\infty$ 时 $m_*\to1$。正逆温度下最大长度的每个磁化向量各有唯一平移不变 Gibbs 态，态族连续且逐点纯。所有正整数 $N$ 均已证明平移不变态分类、磁化连续性和临界零磁化。$N=1,2$ 全题已证。 | $N\ge3$ 排除重入。 |
| `goldstone_limit` | [Goldstone](../../../ONModel3D/QuantumFieldTheory/SpinField/OrderedPhase/Goldstone.lean) 的原名定理已覆盖全体 $N\ge1$。任意正逆温度下、磁化为 $me$ 且 $m>0$ 的平移遍历 Gibbs 态都有全正实尺度的横向自由场极限，含全部混合矩及 $m^2\le βα\le1$。$N=1$ 的极限为零场。 | 已完成。 |

[临界态证明](../../critical-state/work/STATE.md) 与 [相图及有序场证明](STATE.md) 分别列出模块、适用量词及依赖。全称命题均不因特例、条件推论或等价改写而列为完成。

## 齐次外场选态与响应

题面固定在 `e769ab6dff60597937133870caa45190b661c19d`，声明指纹 `dee2c5099711eeeb`。`QFTModel.ONModel3D.StatisticalMechanics.ExternalField.selection_and_response` 已按原量词完整证明，见 [Result](../../../ONModel3D/StatisticalMechanics/ExternalField/Result.lean) 和[证明路线](external-field.md)。结论含 `SelectsPhases` 的七个条款与 `HasPowerBounds` 的两式，$N\ge2$，指数在选取 $N$ 前给定。

## 有限图的 Lee–Yang 无零区

题面固定在 `e769ab6dff60597937133870caa45190b661c19d`，声明指纹 `523f8e95fbb76224`。`QFTModel.ONModel3D.StatisticalMechanics.LeeYang.partition_ne_zero` 已按原量词完整证明，见 [Partition](../../../ONModel3D/StatisticalMechanics/LeeYang/Partition.lean) 和[证明](lee-yang.md)。

## 零场刚度与横向振幅

题面固定在 `e769ab6dff60597937133870caa45190b661c19d`，声明指纹 `5c8fc96260eadcf9`。`QFTModel.ONModel3D.StatisticalMechanics.Stiffness.stiffness_law` 已按原量词完整证明，见 [Result](../../../ONModel3D/StatisticalMechanics/Stiffness/Result.lean) 和[证明](stiffness.md)。

## 数学输入

以下是现有自有论证尚未解决的问题，待研究端给出本机版本及证明位置。

* 对 $N\ge2$ 的任意临界 DLR 态，无对称假设地与参考律比较。对 $N\ge5$ 的普通自由立方盒，另需固定原点的极限识别。自有稿 `96786be` 的 `work/continuity/cap.md`、`7d5f9db` 的 `work/switch/hub.md` 与 `spoke.md` 提供判据，仍缺相应比较不等式或矩收敛。 `65ca409` 和 `dafc055` 的固定平面归约已在 `766026b` 证明，见[临界态进度](../../critical-state/work/STATE.md#中心平面)。仍需 $N\ge5$ 的单面有限窗收敛。`998b48d` 已由 [Directional/Result](../../../ONModel3D/StatisticalMechanics/Directional/Result.lean) 将原第二题等价为未条件化记录同律。带记录的后验唯一性已证，原态的记录同律待证。
* 对每个 $N>2$、所有 $0<γ<δ$，从 $m_*(γ)>0$ 推出 $m_*(δ)>0$。连续性和低温有序性本身不足以推出该蕴含。
* 周期磁化率阈值 $\beta_*$ 与有序起点 $\beta_{\rm ord}$ 的比较已得 $\beta_*\le\beta_{\rm ord}$。反向不等式仍缺数学证明，未作为相图的前提。

## 证明入口与范围

* 两分量相图已由 [PlanarDiagram](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/PlanarDiagram.lean) 闭合。`XY.meanBondSum_eq_plus` 对所有 $β>0$ 给出两端每点能量相同，`planarException_empty` 排除全部例外点。`XY.critical_stationary_unique` 的比较态需平移不变。若要处理任意临界 DLR 态，仍须对每条键分别证明与参考律的期望相等，见 [XY/BondAverage](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/XY/BondAverage.lean) 的 `gibbs_unique_iff_bonds`。
* 自有稿 `fd05cba` 的 `work/continuity/resample.md` 和 `periodic.md` 已接入支撑面唯一、纯性与空间反射。[ZeroMagnetization](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/ZeroMagnetization.lean) 和 [MaximalPhase](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/MaximalPhase.lean) 适用于所有有限 $N$。$N\ge4$ 已由 [Quenched/Formula](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/Quenched/Formula.lean) 完成稀疏压强识别及分类，采用 `e86024e` 的单点边缘紧性。$N=3$ 由 [Three/Classification](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/Three/Classification.lean) 按 `f0303c7` 的 `work/continuity/small.md` 第一节，以平衡二源得到相同凹性。$N=3,4$ 的固定中心比较已按 `27b535f` 的 `work/center-plane/twoblock.md` 接入，复用有序场的径向正关联与 [SignLimit](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/SignLimit.lean) 的 `Sign.isotropic_of_aligned`。
* [FiveLimit](../../../ONModel3D/QuantumFieldTheory/SpinField/OrderedPhase/FiveLimit.lean) 的 `goldstone_limit_of_five_le` 由 `ca6f948` 的 `work/longitudinal-zero/short.md`、`3c22d53` 的 `proof.md` 第 (5)–(9) 式及 `sparse.md` 第 (1) 式得到。[ContinuousLimit](../../../ONModel3D/QuantumFieldTheory/SpinField/OrderedPhase/ContinuousLimit.lean) 的 `goldstone_iff_longitudinal_of_two_le` 对任意 $N\ge2$ 把原题等价为纵向消失。$N=2,3,4$ 沿 `f0303c7` 的 `work/continuity/small.md` 第二节，已由 [Radial/Axis](../../../ONModel3D/QuantumFieldTheory/SpinField/OrderedPhase/Radial/Axis.lean) 将径向正关联、四次球谐和单键两侧扰动合并为纵向消失，见[纵向振幅](STATE.md#纵向振幅)。`835cad9` 的有限窗推广只供复用。
* [单分量相图与有序场](STATE.md#单分量相图与有序场) 采用自有稿 `f109ce4`、`32514dd`。由正边界与自由态逐键同能得到任意单分量平移遍历态达到最大磁化长度。正磁化时再由二值图证明截断二点绝对可和，接 `goldstone_one_of_summable`。本地提交 `b4b9e01` 的 `goldstone_limit` 已由只读 `statement` 核对题面指纹 `dda18b745da43515`。
* 临界态和有序场继续使用同一证明仓。临界自旋场原题已由独立工作区在 `c1512a07` 收口。底层抽样、混合矩及相关估计可直接复用。

## 后续二点与磁化率

[二点衰减](decay.md)已按阈值处的两条原型完成。[磁化率发散集合](susceptibility.md)已证明轴值与盒和乘积下界、压强和对偶能量的部分和界、正场刚度下界及统一对数界。发散集合的估计均保留正逆温度的原量词，未用一般分量数上的区间性。

## 当前四项题面

按[本单元入口](../ENTRY.md#任务)记录 `b2fb4822` 的四项交付状态。原批次的结论与使用范围见上文及[临界态记录](../../critical-state/work/STATE.md)。

| 题面 | 状态与入口 |
| --- | --- |
| `Cylinder.oscillator_spectrum` | [Result](../../../ONModel3D/StatisticalMechanics/Cylinder/Result.lean#L19) 已无条件证明。沿全部偶宽取极限，给出对允许的表示和动量一致的热迹、平移后窗口的确切重数、低能量覆盖与首个单态簇。[证明与核验](cylinder.md#收尾核验)对照冻结版本 `28ff4356`。 |
| `Susceptibility.ShortArm.unique_of_summable` | [Result](../../../ONModel3D/StatisticalMechanics/Susceptibility/ShortArm/Result.lean#L17) 已证明。对 $\beta\notin\mathcal D_N$ 给出全体零场 Gibbs 态中的唯一性及同一态的 `UniformLimit`，允许外自旋随半径改变。[证明与核验](boundary.md#提交与核验)对照冻结版本 `28ff4356`。 |
| `Susceptibility.ShortArm.unique_in_field` | [Result](../../../ONModel3D/StatisticalMechanics/Susceptibility/ShortArm/Result.lean#L28) 已证明。对任意方向和 $h>0$，在原齐次场规格下得到全体 Gibbs 态唯一性，无磁化率假设。[证明与核验](boundary.md#提交与核验)对照冻结版本 `28ff4356`。 |
| `ExternalField.Pole.transverse_pole` | 本批未开工。正逆温度紧区间及 $0<h\le1$ 上的首原子下界与有序紧区间的撤场平方根渐近共用同一选态族和衰减率。 |

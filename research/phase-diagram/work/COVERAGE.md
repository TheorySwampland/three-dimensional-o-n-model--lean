# 目标与覆盖

## 相图原声明

[题面](../input/README.md) 固定在 `d3cdaee229583306ac75e770a8e69e985bf5b0c7`。原命名空间为 `QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram`，声明指纹为 `f2f90959dd2fe451`。对全体 $N$ 的原名定理待证。$N=2$ 的完整特例见 [PlanarDiagram](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/PlanarDiagram.lean) 的 `phase_diagram_two`。第一项已由 [LowTemperature](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/LowTemperature.lean) 的 `criticalBeta_pos` 独立证明。[LengthReduction](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/LengthReduction.lean) 的 `phase_diagram_iff_ordered_length` 左侧与原声明相同。只余有序区遍历态达到最大长度和正磁化集向上封闭。前者逐温度等价于完整分类，也等价于平移不变且内部正交不变的 Gibbs 态唯一。 [VectorDiagram](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/VectorDiagram.lean) 已将 $N\ge4$ 的原题等价为正磁化集向上封闭。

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
| `exists_unique_critical_free_state` | $N=1,2$ 完整，两者均覆盖所有非负逆温度。任意 $N$ 的自由全列极限至多一个，至少一条子列收敛到 Gibbs 态。 | $N\ge3$ 时固定原点全部整数半径的存在性。 |
| `exists_unique_critical_gibbs_state` | $N=1$ 完整。任意 $N$ 都有平移及内部正交不变的临界 Gibbs 态。$N=2$ 与 $N\ge4$ 的临界平移不变 Gibbs 态唯一且在全体 Gibbs 态中纯。正逆温度下两相邻层的联合律确定全律。 | $N\ge2$ 时仍需覆盖没有平移不变假设的所有临界 Gibbs 态。$N=3$ 的临界零磁化仍待证。 |
| `phase_diagram` | 任意 $N$ 有 $1/1000\le β_c(N)\le CN$、充分低温有序、$β\to\infty$ 时 $m_*\to1$。正逆温度下最大长度的每个磁化向量各有唯一平移不变 Gibbs 态，态族连续且逐点纯。零磁化区完整分类。$N=2$ 全题已证。$N\ge4$ 的分类、连续性和临界零磁化已证。$N=1$ 正磁化区及临界分类已证。 | $N=1,3$ 有序遍历态达到最大长度。$N\ge3$ 排除重入。 |
| `goldstone_limit` | 任意 $N$ 的涨落映射存在唯一。任意正逆温度的平移遍历 Gibbs 态有中心化高斯支配和全部混合矩收敛的场律子列。达最大磁化长度时有全正实尺度的高斯牛顿场极限及全部混合矩收敛，有序且 $N\ge2$ 时 $m^2\le βα\le1$、$0\le βℓ\le1$。$N=2$ 与 $N\ge4$ 的题面态均适用。单分量截断二点可和时已有零场全极限。 | $N=2$ 与 $N\ge4$ 余单个紧支纵向测试的方差趋零。$N=3$ 另需从一般有序遍历态得到反射与轴对称。$N=1$ 仍需有序遍历态的截断相关衰减。 |

[临界态证明](../../critical-state/work/STATE.md) 与 [相图及有序场证明](STATE.md) 分别列出模块、适用量词及依赖。全称命题均不因特例、条件推论或等价改写而列为完成。

## 数学输入

以下是现有自有论证尚未解决的问题，待研究端给出本机版本及证明位置。

* 对 $N\ge2$ 的任意临界 DLR 态，无对称假设地与参考律比较。对 $N\ge5$ 的普通自由立方盒，另需固定原点的极限识别。自有稿 `96786be` 的 `work/continuity/cap.md`、`7d5f9db` 的 `work/switch/hub.md` 与 `spoke.md` 提供判据，仍缺相应比较不等式或矩收敛。
* 对每个 $N>2$、所有 $0<γ<δ$，从 $m_*(γ)>0$ 推出 $m_*(δ)>0$。连续性和低温有序性本身不足以推出该蕴含。

## 现有论证的形式化缺口

* 两分量相图已由 [PlanarDiagram](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/PlanarDiagram.lean) 闭合。`XY.meanBondSum_eq_plus` 对所有 $β>0$ 给出两端每点能量相同，`planarException_empty` 排除全部例外点。`XY.critical_stationary_unique` 的比较态需平移不变。若要处理任意临界 DLR 态，仍须对每条键分别证明与参考律的期望相等，见 [XY/BondAverage](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/XY/BondAverage.lean) 的 `gibbs_unique_iff_bonds`。
* 自有稿 `fd05cba` 的 `work/continuity/resample.md` 和 `periodic.md` 已接入支撑面唯一、纯性与空间反射。[ZeroMagnetization](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/ZeroMagnetization.lean) 和 [MaximalPhase](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/MaximalPhase.lean) 适用于所有有限 $N$。$N\ge4$ 已由 [Quenched/Formula](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/Quenched/Formula.lean) 完成稀疏压强识别及分类，采用 `e86024e` 的单点边缘紧性。$N=3$ 的等长论证参见 `work/continuity/anneal.md`。$N=3,4$ 的固定中心比较待接入。
* 自有稿 `ca6f948` 的 `work/longitudinal-zero/short.md` 结合 `3c22d53` 的 `proof.md` 第 (5)–(9) 式及 `sparse.md` 第 (1) 式，给出 $N\ge5$ 固定温度有序态纵向消失的候选证明，待独立复核。与 `work/continuity/transverse.md` 第 (1) 式合用可覆盖原题全部 $N\ge2$ 的自旋。已由 [MaximalLimit](../../../ONModel3D/QuantumFieldTheory/SpinField/OrderedPhase/MaximalLimit.lean) 接入最大磁化态的高斯性与纵横振幅，由 [Longitudinal/Selected](../../../ONModel3D/QuantumFieldTheory/SpinField/OrderedPhase/Longitudinal/Selected.lean) 接入其固定窗倾斜记录的有符号方差序。有限似然重叠、开集上的共线性及系数矛盾见[纵向振幅](STATE.md#纵向振幅)。[VectorLimit](../../../ONModel3D/QuantumFieldTheory/SpinField/OrderedPhase/VectorLimit.lean) 已将高斯极限推至 $N\ge4$ 的全部题面态。四次编码的联合极限、单位盒二点极限、固定强度的稀疏观测及双奇消失已由 [PolynomialLimit](../../../ONModel3D/QuantumFieldTheory/SpinField/OrderedPhase/PolynomialLimit.lean)、[Longitudinal/UnitLimit](../../../ONModel3D/QuantumFieldTheory/SpinField/OrderedPhase/Longitudinal/UnitLimit.lean)、[Longitudinal/SparseLimit](../../../ONModel3D/QuantumFieldTheory/SpinField/OrderedPhase/Longitudinal/SparseLimit.lean) 和 [Longitudinal/DoubleOdd](../../../ONModel3D/QuantumFieldTheory/SpinField/OrderedPhase/Longitudinal/DoubleOdd.lean) 接入。仍需斜轴消元及秩二矛盾在实际读数上的应用。新稿 `835cad9` 的有限窗推广只供复用。
* [EndpointLength](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/EndpointLength.lean) 的 `phase_diagram_one_iff_ordered_length` 将相图单分量特例等价为 $β>β_c$ 时遍历态均达最大磁化长度。单分量稿 `e5f4a3f` 的 `work/continuity/scalar.md` 使用有序温区平移遍历相分类和纯相截断相关指数衰减。两项缺本机 Lean 证明。既有 Ising 临界唯一性不含这两个结论。
* 临界态和有序场继续使用同一证明仓。临界向量场的非零子列与重构由另一独立工作区负责，底层抽样、混合矩及相关估计可直接复用。

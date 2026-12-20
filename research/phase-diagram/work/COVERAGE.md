# 目标与覆盖

## 相图原声明

[题面](../input/README.md) 固定在 `d3cdaee229583306ac75e770a8e69e985bf5b0c7`。原命名空间为 `QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram`，声明指纹为 `f2f90959dd2fe451`。对全体 $N$ 的原名定理待证。$N=2$ 的完整特例见 [PlanarDiagram](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/PlanarDiagram.lean) 的 `phase_diagram_two`。第一项已由 [LowTemperature](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/LowTemperature.lean) 的 `criticalBeta_pos` 独立证明。[LengthReduction](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/LengthReduction.lean) 的 `phase_diagram_iff_ordered_length` 左侧与原声明相同。只余有序区遍历态达到最大长度和正磁化集向上封闭。前者逐温度等价于完整分类，也等价于平移不变且内部正交不变的 Gibbs 态唯一。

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
| `phase_diagram` | 任意 $N$ 有 $1/1000\le β_c(N)\le CN$、充分低温有序、$β\to\infty$ 时 $m_*\to1$。$-1/1000\le β\le1/1000$ 时全体 Gibbs 态唯一。对所有 $β>0$，每个最大长度磁化向量恰有一个平移不变 Gibbs 态，态族连续，且逐点在全 Gibbs 集纯。所有零磁化温度及严格下侧完整分类。单分量正磁化温区与临界分类已证。两分量原题全部成立。 | 单分量只缺有序遍历态达到端点。$N\ge3$ 需有序遍历态等长及排除重入。 |
| `goldstone_limit` | 任意 $N$ 有涨落映射存在唯一。任意 $β>0$ 的遍历 Gibbs 态都有中心化高斯支配、统一偶矩界、场律和全部混合矩同时收敛的子列。达到最大磁化长度时有全正实尺度的高斯牛顿场极限及全部混合矩收敛，$N\ge2$ 有 $m^2\le βα\le1$、$0\le βℓ\le1$。两分量覆盖题面全部态。单分量截断二点可和时已有零场全极限。 | 两分量恰余一个紧支纵向测试的方差趋零。$N\ge3$ 还需该消失及从一般有序遍历态到最大长度的步骤。单分量仍需有序遍历态的截断二点衰减。 |
| `goldstone_limit` | 任意 $N$ 的涨落映射存在唯一。$β>0$ 的平移遍历 Gibbs 态满足中心化高斯支配和统一偶矩界，每列趋于无穷的正实尺度都有场律及全部混合矩同时收敛的子列。全尺度弱收敛足以推出混合矩收敛。每个聚点满足 Laplace 测试的双侧估计。有序时每个非纵向方向的涨落非零。若聚点为题面横向自由场，则 $N\ge2$ 时自动有完整振幅界。单分量截断二点可和时已有零场全极限。对有反射输入的遍历态，所有向量测试的二点沿全部正实尺度收敛，牛顿配对的双线性系数唯一。两分量不需另加反射或选态假设，已得纵横振幅及双侧界。 | 两分量恰余高斯性与一个紧支纵向测试的方差趋零。$N\ge3$ 还需从原题推出反射正性和轴对称。单分量仍需有序遍历态的截断二点衰减。 |

[临界态证明](../../critical-state/work/STATE.md) 与 [相图及有序场证明](STATE.md) 分别列出模块、适用量词及依赖。全称命题均不因特例、条件推论或等价改写而列为完成。

## 数学输入

以下是现有自有论证尚未解决的问题，待研究端给出本机版本及证明位置。

* 对 $N\ge2$ 的任意临界 DLR 态，无对称假设地与参考律比较。对 $N\ge5$ 的普通自由立方盒，另需固定原点的极限识别。自有稿 `96786be` 的 `work/continuity/cap.md`、`7d5f9db` 的 `work/switch/hub.md` 与 `spoke.md` 提供判据，仍缺相应比较不等式或矩收敛。
* 对每个 $N>2$、所有 $0<γ<δ$，从 $m_*(γ)>0$ 推出 $m_*(δ)>0$。连续性和低温有序性本身不足以推出该蕴含。

## 现有论证的形式化缺口

* 两分量相图已由 [PlanarDiagram](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/PlanarDiagram.lean) 闭合。`XY.meanBondSum_eq_plus` 对所有 $β>0$ 给出两端每点能量相同，`planarException_empty` 排除全部例外点。`XY.critical_stationary_unique` 的比较态需平移不变。若要处理任意临界 DLR 态，仍须对每条键分别证明与参考律的期望相等，见 [XY/BondAverage](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/XY/BondAverage.lean) 的 `gibbs_unique_iff_bonds`。
* 自有稿 `fd05cba` 的 `work/continuity/resample.md` 和 `work/continuity/periodic.md` 已接入支撑面唯一、纯性与空间反射。[ZeroMagnetization](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/ZeroMagnetization.lean) 和 [MaximalPhase](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/MaximalPhase.lean) 适用于所有有限 $N$。$N\ge3$ 等长参见 `work/continuity/anneal.md` 和 `sphere.md`。$N\ge3$ 的平面条件比较、单点球谐公式与高次零点论证见[有序区的遍历态长度](STATE.md#有序区的遍历态长度)。$N\ge4$ 的 [Quenched/Variational](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/Quenched/Variational.lean) 尚需遍历态族紧性与稀疏压强变分式。临界处 $m_*=0$ 仍需证明，且平移不变唯一性本身不覆盖任意外界。$N=3,4$ 的固定中心比较也待接入。
* 自有稿 `ca6f948` 的 `work/longitudinal-zero/short.md` 结合 `3c22d53` 的 `proof.md` 第 (5)–(9) 式及 `sparse.md` 第 (1) 式，给出 $N\ge5$ 固定温度有序态纵向消失的候选证明，待独立复核。与 `work/continuity/transverse.md` 第 (1) 式合用可覆盖原题全部 $N\ge2$ 的自旋。已由 [MaximalLimit](../../../ONModel3D/QuantumFieldTheory/SpinField/OrderedPhase/MaximalLimit.lean) 接入最大磁化态的高斯性与纵横振幅，由 [Longitudinal/Selected](../../../ONModel3D/QuantumFieldTheory/SpinField/OrderedPhase/Longitudinal/Selected.lean) 接入其固定窗倾斜记录的有符号方差序。有限似然重叠、开集上的共线性及系数矛盾见[纵向振幅](STATE.md#纵向振幅)。还需稀疏观测的统计极限、四次以内联合长波和消元。新稿 `835cad9` 的有限窗推广只供复用。
* [EndpointLength](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/EndpointLength.lean) 的 `phase_diagram_one_iff_ordered_length` 将相图单分量特例等价为 $β>β_c$ 时遍历态均达最大磁化长度。单分量稿 `e5f4a3f` 的 `work/continuity/scalar.md` 使用有序温区平移遍历相分类和纯相截断相关指数衰减。两项缺本机 Lean 证明。既有 Ising 临界唯一性不含这两个结论。
* 临界态和有序场继续使用同一证明仓。临界向量场的非零子列与重构由另一独立工作区负责，底层抽样、混合矩及相关估计可直接复用。

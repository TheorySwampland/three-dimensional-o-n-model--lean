# 目标与覆盖

## 相图原声明

[题面](../input/README.md) 固定在 `d3cdaee229583306ac75e770a8e69e985bf5b0c7`。原命名空间为 `QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram`，声明指纹为 `f2f90959dd2fe451`。原名定理待证。第一项已由 [LowTemperature](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/LowTemperature.lean) 的 `criticalBeta_pos` 独立证明。[PhaseReduction](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/PhaseReduction.lean) 的 `phase_diagram_iff_ergodic` 左侧与原声明相同。其余条件只需在 $β>1/1000$ 证明遍历态等长、同磁化向量唯一、在全体 Gibbs 态中极端及正磁化集向上封闭。连续性已从等长推出。[IsotropicPhase](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/IsotropicPhase.lean) 的 `phase_diagram_iff_isotropic` 给出另一组等价条件。分类相当于平移且内部正交不变的 Gibbs 态唯一，并存在一个平移不变纯态在磁化向量稳定子下不变。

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
| `exists_unique_critical_gibbs_state` | $N=1$ 完整。$N=2$ 的临界自由态已构造，已证平移不变、内部正交不变及 DLR。任意 $N$ 都有临界周期聚点同时满足平移不变、内部正交不变与 DLR。正逆温度下任意相邻两坐标层联合律确定整个 Gibbs 态。 | $N\ge2$ 时任意 Gibbs 态的唯一性，不能预设对称。 |
| `phase_diagram` | 任意 $N$ 的 $1/1000\le β_c(N)\le CN$、充分低温有序及 $β\to\infty$ 时 $m_*\to1$。在 $-1/1000\le β\le 1/1000$ 有全体 Gibbs 态唯一、零磁化、连续性及完整分类。任意温度下有磁化上界、最大值、上半连续性、所有零点的连续性、严格下侧零磁化，及分类的三项逐遍历态等价条件。单分量有完整正磁化温区、临界及下侧分类、各端点态唯一且纯。两分量在非负逆温度上磁化不减且右连续，严格上侧有序。对齐边界参考态沿任意穷尽区域收敛，平移遍历且纯，达到最大磁化。正逆温度上至多可数例外集外已证两分量相图全部逐温度条款。 | 单分量只缺有序区遍历态达到端点。两分量只缺在 $β>1/1000$ 排除自由与对齐两端每点三键期望和不等。$N\ge3$ 的一般分类仍待证。$N>2$ 还需排除重入。 |
| `goldstone_limit` | 任意 $N$、任意正实尺度的题面涨落映射存在唯一、连续，所有有限阶混合矩可积，按磁化居中时均值为零。单分量横向核恒零。 | 对每个有磁化遍历态构造同一个全尺度弱极限及全部混合矩极限，证明高斯、振幅界及纵向零。 |

[临界态证明](../../critical-state/work/STATE.md) 与 [相图及有序场证明](STATE.md) 分别列出模块、适用量词及依赖。全称命题均不因特例、条件推论或等价改写而列为完成。

## 数学输入

以下是现有自有论证尚未解决的问题，待研究端给出本机版本及证明位置。

* 对 $N\ge2$ 的任意临界 DLR 态，无对称假设地与参考律比较。对 $N\ge5$ 的普通自由立方盒，另需固定原点的极限识别。自有稿 `96786be` 的 `work/continuity/cap.md`、`7d5f9db` 的 `work/switch/hub.md` 与 `spoke.md` 提供判据，仍缺相应比较不等式或矩收敛。
* 对每个 $N>2$、所有 $0<γ<δ$，从 $m_*(γ)>0$ 推出 $m_*(δ)>0$。连续性和低温有序性本身不足以推出该蕴含。
* 对 $N\ge5$ 的有序遍历态，排除纵向振幅 $a_L>0$，包括全尺度极限所需的每个聚点。

## 现有论证的形式化缺口

* [PlanarClassification](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/PlanarClassification.lean) 给出两分量的 `phase_diagram_two_iff_equal_energy` 和 `phase_diagram_two_off_countable`。由自有稿 `35142982` 已接入零磁化时对齐态的内部正交不变性，已证有限红蓝流各自的概率律、阶乘矩、指数矩界、固定窗口逐项概率极限及有序分支四单位荷严格正性。`work/continuity/current.md`、`order.md` 的全格双流、配对轨道及能量等式尚未完成。例外集至多可数并未排除某一特定临界点。
* 任意 $N\ge3$ 的齐次分类及连续性有自有研究稿。高温区间和低温有序性已证明。仍需接入同磁化向量唯一、等长、纯性和反射正性等证明。$N=3,4$ 的固定中心比较与 $N=2,3,4$ 的横向极限也有数学路径。
* [EndpointLength](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/EndpointLength.lean) 的 `phase_diagram_one_iff_ordered_length` 将相图单分量特例等价为 $β>β_c$ 时遍历态均达最大磁化长度。单分量稿 `e5f4a3f` 的 `work/continuity/scalar.md` 使用有序温区平移遍历相分类和纯相截断相关指数衰减。两项缺本机 Lean 证明。既有 Ising 临界唯一性不含这两个结论。
* 临界态和有序场继续使用同一证明仓。临界向量场的非零子列与重构由另一独立工作区负责，底层抽样、混合矩及相关估计可直接复用。

# 三维 $O(N)$ 的有序谱和边界唯一性

[证明记录](work/STATE.md) · [覆盖范围](work/COVERAGE.md) · [临界态](../critical-state/ENTRY.md) · [数学来源](input/README.md)

## 任务

以本页四条主线为交付范围。保留在途证明、已有定理和当前分工。各题链接固定到[精简前的题面版本](https://github.com/ACACIA0047/constructive-qft--comparator/blob/b2fb48224d7bbe2c862bb1995bd13ae85070efce/QFTModel/ONModel3D/README.zh.md)，保留的声明沿用同一完整类型。备选题与[旧版顺序](https://github.com/TheorySwampland/three-dimensional-o-n-model--lean/blob/b1597d8328dd3aa835fd36fb8706f01aa97dc75d/research/phase-diagram/ENTRY.md)仅供查阅。旧批次中归并的结论按需作为同题步骤，工具引理按实际依赖实现，不逐条交付。

| 顺序 | 固定声明 | 类型指纹 |
| --- | --- | --- |
| 1 | [`Cylinder.oscillator_spectrum`](https://github.com/ACACIA0047/constructive-qft--comparator/blob/b2fb48224d7bbe2c862bb1995bd13ae85070efce/QFTModel/ONModel3D/StatisticalMechanics/Cylinder/Challenge.lean#L12) | `a120a0495f9883c5` |
| 2 | [`Susceptibility.ShortArm.unique_of_summable`](https://github.com/ACACIA0047/constructive-qft--comparator/blob/b2fb48224d7bbe2c862bb1995bd13ae85070efce/QFTModel/ONModel3D/StatisticalMechanics/Susceptibility/ShortArm/Challenge.lean#L15) | `3000c8c7257b0ad5` |
| 3 | [`Susceptibility.ShortArm.unique_in_field`](https://github.com/ACACIA0047/constructive-qft--comparator/blob/b2fb48224d7bbe2c862bb1995bd13ae85070efce/QFTModel/ONModel3D/StatisticalMechanics/Susceptibility/ShortArm/Challenge.lean#L40) | `3f8fda2444dc0ad5` |
| 4 | [`ExternalField.Pole.transverse_pole`](https://github.com/ACACIA0047/constructive-qft--comparator/blob/b2fb48224d7bbe2c862bb1995bd13ae85070efce/QFTModel/ONModel3D/StatisticalMechanics/ExternalField/Pole/Challenge.lean#L13) | `fbce30f6700e6825` |

上表的命名空间前缀为 `QFTModel.ONModel3D.StatisticalMechanics`。分量数均为 $N\ge2$，正逆温度。相图分类、定心、非零外场选态和任意边界唯一性分别按原型验收。

## 有序长柱的横向振子谱

[独立题面](https://github.com/ACACIA0047/constructive-qft--comparator/blob/a3f09eb772adb682d96ac4463ac87a7f48166b0d/QFTModel/ONModel3D/StatisticalMechanics/Cylinder/Challenge.lean) `Cylinder.oscillator_spectrum`，版本 `a3f09eb7`。按[题源和计数约定](input/README.md#ordered-cylinder)取固定 $N\ge2$、固定正逆温度和 $m_*>0$。先取无穷柱长，再沿全部偶宽 $L$ 放大周期正方形截面。每个表示、动量和窗口共用同一真空归一化和体刚度。主要落点为 `ONModel3D/StatisticalMechanics/Cylinder/`。排在发散集合的估计之后，不改变在途任务。

按内部次数 $n(R)\le D\sqrt L$ 及全部横动量一致验收热迹与整数重数，并验收任意有界 $LE$ 窗口的覆盖。$4\pi$ 附近是不变子空间的首个正能量簇，总重数十、零动量二。计数按固定小窗口，允许有限宽度时分裂。无需逐能级温度导数。

延续 [Cylinder](../../ONModel3D/StatisticalMechanics/Cylinder/) 已有的谱分块和重数计算，见[证明记录](work/cylinder.md)。有限连通截面的奇偶首谱单独备选。

## 可和温度与非零场的全体 Gibbs 态唯一性

先接[零场可和区](input/README.md#boundary-screening)，再接齐次非零场。主要落点为 `ONModel3D/StatisticalMechanics/Susceptibility/ShortArm/`。

* **零场。** 对 $\beta\notin\mathcal D_N$，要求存在唯一全体 Gibbs 态，且所有远处确定外自旋给出同一固定窗极限。保留题面中的一致性。不假设发散集连通，不推及 $\beta_*$ 或 $\beta_{\rm ord}$。单臂、内盒熵和总变差界按需在此证明内使用。
* **非零外场。** 对每个方向和 $h>0$，与所有满足场 Gibbs 条件的概率律比较。已有平移不变选态与纯性可直接复用。非齐次场与定量屏蔽估计按需用于证明，不另行验收。

## 横向平面谱的最低质量

按[题源](input/README.md#transverse-pole)在 `ONModel3D/StatisticalMechanics/ExternalField/Pole/` 接同一选态族的两个结论。每个正紧温区及 $0<h\le1$ 上，未归一化平面和的首质量原子有一致正下界。仅在有序集内的紧区间要求撤场平方根渐近。两句共用一个衰减率与零场刚度，不假设排除重入或原子孤立。

## 独立备选

以下十二条另行选题，不列入本轮交付。查阅[数学来源](input/README.md)时保留各自温度、外场和体积极限次序。

| 物理问题 | 备选题面 |
| --- | --- |
| 边界衰减率 | [`Susceptibility.ShortArm.Rate.transverse_mass_rates`](https://github.com/ACACIA0047/constructive-qft--comparator/blob/b2fb48224d7bbe2c862bb1995bd13ae85070efce/QFTModel/ONModel3D/StatisticalMechanics/Susceptibility/ShortArm/Rate/Challenge.lean#L16) |
| 两个起点 | [`Susceptibility.Surface.surface_thresholds`](https://github.com/ACACIA0047/constructive-qft--comparator/blob/b2fb48224d7bbe2c862bb1995bd13ae85070efce/QFTModel/ONModel3D/StatisticalMechanics/Susceptibility/Surface/Challenge.lean#L15) |
| 有序长柱 | [`Cylinder.Harmonic.leading_multiplets`](https://github.com/ACACIA0047/constructive-qft--comparator/blob/b2fb48224d7bbe2c862bb1995bd13ae85070efce/QFTModel/ONModel3D/StatisticalMechanics/Cylinder/Harmonic/Challenge.lean#L13) |
| 联合压强 | [`Susceptibility.Rotation.pressure_curvature`](https://github.com/ACACIA0047/constructive-qft--comparator/blob/b2fb48224d7bbe2c862bb1995bd13ae85070efce/QFTModel/ONModel3D/StatisticalMechanics/Susceptibility/Rotation/Challenge.lean#L28) |
| 联合压强 | [`Susceptibility.Rotation.Ordered.planar_expansion`](https://github.com/ACACIA0047/constructive-qft--comparator/blob/b2fb48224d7bbe2c862bb1995bd13ae85070efce/QFTModel/ONModel3D/StatisticalMechanics/Susceptibility/Rotation/Ordered/Challenge.lean#L25) |
| 联合压强 | [`Susceptibility.Rotation.Ordered.Profile.periodic_pressure`](https://github.com/ACACIA0047/constructive-qft--comparator/blob/b2fb48224d7bbe2c862bb1995bd13ae85070efce/QFTModel/ONModel3D/StatisticalMechanics/Susceptibility/Rotation/Ordered/Profile/Challenge.lean#L16) |
| 荷密度起点 | [`Susceptibility.Edge.pressure_at_mass_edge`](https://github.com/ACACIA0047/constructive-qft--comparator/blob/b2fb48224d7bbe2c862bb1995bd13ae85070efce/QFTModel/ONModel3D/StatisticalMechanics/Susceptibility/Edge/Challenge.lean#L31) |
| 荷密度起点 | [`Susceptibility.Edge.xy_charge_energy`](https://github.com/ACACIA0047/constructive-qft--comparator/blob/b2fb48224d7bbe2c862bb1995bd13ae85070efce/QFTModel/ONModel3D/StatisticalMechanics/Susceptibility/Edge/Challenge.lean#L42) |
| 有序相路径 | [`Susceptibility.RootedPath.Profile.joint_profile`](https://github.com/ACACIA0047/constructive-qft--comparator/blob/b2fb48224d7bbe2c862bb1995bd13ae85070efce/QFTModel/ONModel3D/StatisticalMechanics/Susceptibility/RootedPath/Profile/Challenge.lean#L15) |
| 有限体积估计 | [`ProjectedMoment.moment_comparison_iff`](https://github.com/ACACIA0047/constructive-qft--comparator/blob/b2fb48224d7bbe2c862bb1995bd13ae85070efce/QFTModel/ONModel3D/StatisticalMechanics/ProjectedMoment/Challenge.lean#L13) |
| 有限体积估计 | [`Susceptibility.WeakBond.weak_bond_decay`](https://github.com/ACACIA0047/constructive-qft--comparator/blob/b2fb48224d7bbe2c862bb1995bd13ae85070efce/QFTModel/ONModel3D/StatisticalMechanics/Susceptibility/WeakBond/Challenge.lean#L12) |
| 耦合与连通性 | [`Susceptibility.ChargeFlow.xy_charge_transport`](https://github.com/ACACIA0047/constructive-qft--comparator/blob/b2fb48224d7bbe2c862bb1995bd13ae85070efce/QFTModel/ONModel3D/StatisticalMechanics/Susceptibility/ChargeFlow/Challenge.lean#L25) |

## 已验收的输入

已验收的输入包括[外场选态和响应](../../ONModel3D/StatisticalMechanics/ExternalField/Result.lean)、[有限图无零区](../../ONModel3D/StatisticalMechanics/LeeYang/Partition.lean)和[零场刚度](../../ONModel3D/StatisticalMechanics/Stiffness/Result.lean)。见[原验收范围与来源](https://github.com/TheorySwampland/three-dimensional-o-n-model--lean/blob/b1597d8328dd3aa835fd36fb8706f01aa97dc75d/research/phase-diagram/ENTRY.md#L11-L42)。

## 磁化率阈值处的二点衰减

见[二点衰减记录](work/decay.md)。在 $\beta_*$ 的轴向消失已覆盖全部 $N\ge2$，严格幂次与盒和上界已覆盖 $2\le N\le4$。自由 XY 温段另用其自由态，不假定两个起点相同。

## 磁化率发散集合上的估计

[四条声明](work/susceptibility.md)均已验收。增压幂界和二进可和性取自同一个 `Pressure.estimates`。使用这些结果时保留各自的量词。

[`axial_product_lower_bound`](https://github.com/ACACIA0047/constructive-qft--comparator/blob/b2fb48224d7bbe2c862bb1995bd13ae85070efce/QFTModel/ONModel3D/StatisticalMechanics/Susceptibility/Challenge.lean#L14) · [`field_stiffness_lower_bound`](https://github.com/ACACIA0047/constructive-qft--comparator/blob/b2fb48224d7bbe2c862bb1995bd13ae85070efce/QFTModel/ONModel3D/StatisticalMechanics/Susceptibility/Challenge.lean#L36) · [`pressure_energy_powers`](https://github.com/ACACIA0047/constructive-qft--comparator/blob/b2fb48224d7bbe2c862bb1995bd13ae85070efce/QFTModel/ONModel3D/StatisticalMechanics/Susceptibility/Challenge.lean#L49) · [`pressure_energy_summability`](https://github.com/ACACIA0047/constructive-qft--comparator/blob/b2fb48224d7bbe2c862bb1995bd13ae85070efce/QFTModel/ONModel3D/StatisticalMechanics/Susceptibility/Challenge.lean#L23)

## 证明复用
先对照[覆盖范围](work/COVERAGE.md)、[已有论证](input/README.md#research-arguments)和本次目标的完整量词。已有候选证明时，优先把它写成 Lean，按需核对当前步骤的前提。可直接调整局部证明。只有新路线明显能立即闭合且优势很大时，才改走新路线。若确实缺少实质数学论证，写清所缺的命题和引用位置，交给研究端，同时继续能独立推进的部分。

上文各目录说明成果放在哪里。为复用证明，可以修改本仓任何相关 Lean 实现，保持题面含义和原有定理成立。例如，若一个结果原来只在特定温度使用，而证明适用于更大的温区，可以在原处提取一般引理，用它保留原定理，并从新模块直接引用。并行时由主端协调同一文件的修改，共用引理由一处提供。

查找已有的声明或更强的定理，尤其注意单分量与 Ising 的对应。可在仓根用 `../../Data/three-dimensional-ising--lean-index/lean-find --on <关键词>` 查询本工程、固定版 Ising 和 Mathlib 的声明，用默认模式查 [Ising 开发树](../../README.md#reusing-ising-proofs)。常用的概率、遍历论和分析工具也查 GitHub 上的 Lean 库。检索命中后，对照假设、归一化、极限顺序和共同见证，在实际导入环境用 `#check @<声明全名>` 和 `#print axioms <声明全名>` 核对。引用外部实现时保留出处和版本，核查许可证与工具链兼容性。

## 并行与验收

可以将独立的引理、构造或库检索交给子代理。分工时写清已有论证的位置、目标声明、依赖和各自负责的文件。主端负责公共接口、合并及最终验收。多路写作共用一个 Lake 工程，按依赖顺序调度编译，避免多端同时重建同一批模块。

按改动模块做增量检查，使用对应的单文件工具或在仓根运行 `lake build +<模块名>:olean`，再检查受影响的下游。按可独立核对的批次提交各自的改动，交付时注明提交、声明全名、检查范围与缺口。以各项目标注明的完整题面和版本为准，区分已证分项与完整结论。

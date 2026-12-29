# 三维 XY 联合欧氏极限的证明记录

[形式化路线图](../formalization.md) · [角流记录](current.md) · [应力记录](stress.md) · [定义](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/ConformalFieldTheory/Joint/Definition.lean)

| 声明 | 题面类型指纹 | 状态 |
| --- | --- | --- |
| `ConformalFieldTheory.Joint.exists_joint_euclidean_limit` | `fd96c2acfb0037ba` | 已证并核验，只用题面原有的假设 |

陈述与题面逐字一致，只用标准公理，在 [Joint/Existence.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/ConformalFieldTheory/Joint/Existence.lean)。磁极限改用联合分布重建接口 `Planar.Joint.Limit` 的版本同在该文件，名称加 `_of_joint`。该版本已在题面版本 `077107901c073a37` 的定义下，以题面名称通过本机 Lean 内核核验，类型指纹相符。核验与角流三条同批进行，范围和换用的中间证明见[角流记录](current.md#核验)。

固定同一个 `IsConformalScalingLimit ν S z μ M W K Δ`。结论是存在 `Cj Ct U G`，使自旋、键流和一枚固定有限支撑的格点张量 `U` 的任意混合词，在互异点上连同全部差商收敛到同一个混合核 `G`，并满足共形协变、反射正性、两种守恒律、应力的共形 Ward 恒等式和流的内部 Ward 恒等式。旁观的插入可以是任一种场。多枚应力在重合点的接触项不在题面内。

## 证明

题源是 `xy-stress/joint.md` 的格点取限与式 (1)，路线有改动：**混合核由原格取限定义，不先构造连续混合核。** 键流与半宽 $h$ 的反对称磁点对之差、固定张量与半宽 $h$ 的六对磁点之差，在固定物理半径上的预测都随 $h$ 趋零，且对格距一致。所以可逐槽替换，任一种守恒场都能在其余插入任意时拆成磁点对。应力的性质由此从已证的应力核传来，流的性质从已证的流核传来。

| 模块（`Joint/` 下） | 内容 |
| --- | --- |
| `Split` | 接口 `IsSplit`：一枚流或一枚应力在任意旁观插入下的点裂，含任意阶导数 |
| `Tensor` | 固定张量 `localTensor`，由两个固定宽度的六对模板除以常数定标得到，满足 `IsLocalTensor` |
| `Compact` | 混合词差商的一致上界、光滑子列极限、可忽略误差的逐槽替换，以及六对替换 `quad` |
| `Limit` | 磁点对替换 `pair`，极限的唯一性，存在定理 `exists_split` |
| `Mirror` | 由格点直接取得置换、线性、内部对称、反射正性，以及限制到两个纯核 |
| `Covariant` | 相似变换与反演，对流的枚数归纳 |
| `Conserved` | 两种守恒律与流的内部 Ward 恒等式 |
| `Flux`、`Ward` | 共形 Ward 恒等式。活动球内不展开磁点对，用全部插入的响应之和为零把荷移到其余插入 |
| `Assembly`、`Existence` | 总装与最终声明 |

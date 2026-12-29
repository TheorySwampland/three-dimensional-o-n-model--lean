# 三维 XY 角流的证明记录

[形式化路线图](../formalization.md) · [应力记录](stress.md) · [定义](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Current/Definition)

固定同一个 `IsConformalScalingLimit ν S z μ M W K Δ`。目标是四条声明，数学依据是题源 `d07ea4c` 的 `xy-stress/{noether,splitting,insertion}.md` 及其引用。

| 声明 | 题面类型指纹 | 状态 |
| --- | --- | --- |
| 连续流 `Continuum.exists_conformal_current` | `e78228cb5cac94a8` | 已证并核验，只用题面原有的假设 |
| 格点流 `Lattice.exists_lattice_current` | `8b0d552982c9a5e8` | 已证并核验，只用题面原有的假设 |
| 点裂 `Lattice.PointSplitting.current_point_splitting` | `9f8865821b8caca4` | 已证并核验，只用题面原有的假设 |
| 模型总题 `Lattice.exists_critical_xy_current` | `ff90953e1a2999d7` | 未证。现有 `Lattice.exists_critical_xy_current_of_limit`，另需前提 `Lattice.HasMagneticLimit` |

已证三条的陈述与题面逐字一致，只用标准公理，并已在题面版本 `077107901c073a37` 的定义下通过本机 Lean 内核[核验](#核验)。模型总题尚未核验。

模块在 [Planar/Current](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Current) 下。其中 `Field`、`Twist` 两个目录属于柱扭转曲率上界，不在本页。

## 前提

| 前提 | 用于 | 状态 |
| --- | --- | --- |
| `Displacement.NineStep hν` | 四条声明 | 已证，`Scaling.Equator.Window.Ramp.Shell.nine_free`。由它得 `Recovery.of_nine` 与 `NineStep.singleBox` |
| 磁极限与竞争极限分类 | 只有 `exists_critical_xy_current` | 上游，未证 |

连续流、格点流、点裂三条在各自目录的 `Existence.lean`，磁极限改用联合分布重建接口 `Planar.Joint.Limit` 的版本在同目录的 `Joint.lean`，名称加 `_of_joint`，其余不变。模型总题的条件版本也在 `Lattice/Existence.lean`。柱扭转曲率上界 `Current.bounded_twist` 已无前提成立。

## 核验

题面的 `IsConformalScalingLimit` 用联合分布重建，对应本仓的 `Planar.Joint.Limit`。所以核验取连续流、格点流、点裂的 `_of_joint` 版本，放回题面的定义，并改用题面名称。[联合欧氏极限](joint.md)同批核验。

* **内核检查。** 四条定理的依赖共 12,946 个项目模块、119,106 个声明。其中 523 个由题面环境提供，其余 118,583 个分 29 段依次送入 Lean 内核，全部通过。
* **类型与公理。** 读回全部分段后，四条的类型指纹与题面相符。再从题面源码取出声明原文，用已核验的定理证明，两边的类型表达式相同。公理只有 `propext`、`Classical.choice` 和 `Quot.sound`，没有导入题面中的待证声明。
* **换用的证明。** 有 21 条中间引理在核验时换用了同一类型的另一份证明，内核检查的是换用后的证明。题面和本仓源码都没有改动。

| 换用的引理 | 条数 | 原因 |
| --- | --- | --- |
| 应力及其依赖中的引理 | 7 | 沿用[应力核验](stress.md#核验进度)的精简证明，以控制内存 |
| `Lattice/Sector` 中的引理 | 11 | 控制内存 |
| `Lattice/Unique` 的 `exists_majorant`、`exists_symmetric_bump`、`front_zero` | 3 | 本地编译文件与 `exists_plateau` 现有的隐含参数次序不合。所在的三个源文件已按现有源码重新编译通过 |

## 已证

* **定义流。** `Multiple.kernel K Δ B` 是反对称磁点对的极限，各流宽度独立，方向可变，含任意阶位置导数（`kernel_splitting`、`kernel_uniform`）。共形性与守恒在 `Primary`。反演把一对磁点变成一对磁点，所以不需要角向分解。
* **系数。** `SpinOne` 给出点裂平方的极限，三点系数 $-1/(4\pi)$，二点系数 $1/(16\pi^2B)$。`Assembly.spinOneValue_pos` 给 $B>0$。
* **重叠磁窗。** `Insertion` 给单流的表示、光滑性、单位荷 Ward 恒等式，以及连续点裂在局部 $L^{12/11}$ 中的强收敛。
* **格点界。** `Lattice/Bound` 给任意多枚键流和自旋的联合上界，沿任意趋零格距列抽取光滑极限，并把全格距收敛归结为极限的唯一性。
* **格点 Ward 恒等式。** `Lattice/Contact` 在无限体积自由态上精确成立，磁窗任意重叠。同处有单流的涂抹极限和强收敛。
* **不为零。** `Lattice/Identify` 用一只盒、一面镜的恢复证明 $B>0$，并证明键流的极限由能量恰为二的磁向量表示。
* **逐槽替换。** `Lattice/Replace` 由单枚流的一致推出任意混合关联的一致。
* **变宽点裂。** `Lattice/PointSplitting` 给互异点的混合极限（任意方向、任意多槽、全部差商）和移动格点对的强收敛，前提为 `SingleBox ν`。
* **流的唯一性。** 能量二的守恒极向量若在每个磁词上荷为零，则为零（`Lattice/Net/Assemble` 的 `neutral_zero`，前提为 `SingleBox ν`）。沿原稿的薄层论证，改用随机平移的稀疏盒层（`Lattice/Layer`），细缝、粗格附近和端面的估计不再需要。盒内的有界读数由有限份磁量代替（`Lattice/Net`）。由此每个键流极限等于点裂核。
* **行列式扇区的二次幂**（题源 `xy-cft/oddgain/determinant.md`）。`Lattice/Sector` 的 `quadratic_transfer`：支在一只盒内、带行列式特征且对格点反演为奇的有界读数，预测的一阶矩随半径至少按二次幂衰减，前提为 `SingleBox ν`。两个窗颜色数都为奇的情形（`oddDetection`）沿违反列取极限泛函，由正折叠、镜像重叠和大盒 Ward 恒等式推出它在所有自旋词上为零。全程只用一阶绝对矩，不用题源中的六阶矩。

能量不超过二的行列式伪标量在轴向键上由对称性排除，在一般方向的格点对上由上一条排除。

## 剩余步骤

1. 磁极限与竞争极限分类（`Lattice.HasMagneticLimit`）已[归约](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/ConformalFieldTheory/Singleton.lean)为一只非零探针的聚点集是单点。得到单点性后，由 `exists_critical_xy_current_of_limit` 去前提，改用题面名称 `exists_critical_xy_current`，并给出联合分布接口的版本。
2. 模型总题去前提后，按[同样的办法](#核验)核验。

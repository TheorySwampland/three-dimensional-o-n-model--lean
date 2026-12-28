# 三维 XY 角流的证明记录

[形式化路线图](../formalization.md) · [应力记录](stress.md) · [定义](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Current/Definition)

固定同一个 `IsConformalScalingLimit ν S z μ M W K Δ`。目标是四条声明：`Continuum.exists_conformal_current`、`Lattice.exists_lattice_current`、`Lattice.exists_critical_xy_current`、`Lattice.PointSplitting.current_point_splitting`，题面类型指纹依次为 `e78228cb5cac94a8`、`8b0d552982c9a5e8`、`ff90953e1a2999d7`、`9f8865821b8caca4`。**四条都已有条件总装，结论与题面一致，仍带下列前提。** 数学依据是题源 `d07ea4c` 的 `xy-stress/{noether,splitting,insertion}.md` 及其引用。

模块在 [Planar/Current](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Current) 下。其中 `Field`、`Twist` 两个目录属于柱扭转曲率上界，不在本页。

## 前提

| 前提 | 用于 | 状态 |
| --- | --- | --- |
| `Displacement.NineStep hν` | 四条 | 上游，未证。由它得 `Recovery.of_nine` 与 `NineStep.singleBox` |
| 磁极限与竞争极限分类 | 只有 `exists_critical_xy_current` | 上游，未证 |
| `Sector.OddDetection ν` | 只有 `current_point_splitting` | 本页，只差一条 Ward 界 |

对应的条件定理是 `Continuum.exists_conformal_current_of_nine`、`Lattice.exists_lattice_current_of_nine`、`Lattice.exists_critical_xy_current_of_nine`、`Lattice.PointSplitting.current_point_splitting_of_nine`，只用标准公理。柱扭转曲率上界 `Current.bounded_twist` 已无前提成立。

## 已证

* **定义流。** `Multiple.kernel K Δ B` 是反对称磁点对的极限，各流宽度独立，方向可变，含任意阶位置导数（`kernel_splitting`、`kernel_uniform`）。共形性与守恒在 `Primary`。反演把一对磁点变成一对磁点，所以不需要角向分解。
* **系数。** `SpinOne` 给出点裂平方的极限，三点系数 $-1/(4\pi)$，二点系数 $1/(16\pi^2B)$。`Assembly.spinOneValue_pos` 给 $B>0$。
* **重叠磁窗。** `Insertion` 给单流的表示、光滑性、单位荷 Ward 恒等式，以及连续点裂在局部 $L^{12/11}$ 中的强收敛。
* **格点界。** `Lattice/Bound` 给任意多枚键流和自旋的联合上界，沿任意趋零格距列抽取光滑极限，并把全格距收敛归结为极限的唯一性。
* **格点 Ward 恒等式。** `Lattice/Contact` 在无限体积自由态上精确成立，磁窗任意重叠。同处有单流的涂抹极限和强收敛。
* **不为零。** `Lattice/Identify` 用一只盒、一面镜的恢复证明 $B>0$，并证明键流的极限由能量恰为二的磁向量表示。
* **逐槽替换。** `Lattice/Replace` 由单枚流的一致推出任意混合关联的一致。
* **变宽点裂。** `Lattice/PointSplitting` 给互异点的混合极限（任意方向、任意多槽、全部差商）和移动格点对的强收敛，只余 `QuadraticTransfer`。

* **流的唯一性。** 能量二的守恒极向量若在每个磁词上荷为零，则为零（`Lattice/Net/Assemble` 的 `neutral_zero`，前提为 `SingleBox ν`）。沿原稿的薄层论证，改用随机平移的稀疏盒层（`Lattice/Layer`），细缝、粗格附近和端面的估计不再需要。盒内的有界读数由有限份磁量代替（`Lattice/Net`）。由此每个键流极限等于点裂核。

## 还缺

**行列式扇区的二次幂**（题源 `xy-cft/oddgain/determinant.md`），在 `Lattice/Sector`。`quadraticTransfer` 把变宽点裂所需的一步归结为 `OddDetection`，即两个窗的颜色数都为奇时，单镜范数按二次幂衰减且系数可任意小。反设下由违反列造出的极限泛函已满足抽象结构 `Functional.Source` 的全部性质，只差大盒上的 Ward 恒等式（`Sector/Ward`）。抽象论证 `Functional.vanishes_of_limit` 与最后的矛盾 `oddDetection_of_source` 都已证。

能量不超过二的行列式伪标量在轴向键上由对称性排除，在一般方向的格点对上只能由这一步排除。

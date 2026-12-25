# XY 全格距判据

## 固定版本

题面取 `constructive-qft-comparator@05dfa3adc480116a0ee90434f7c92ae1ccf74996` 的 `QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Challenge.lean`，任务入口取 [5cb4ab4b](https://github.com/TheorySwampland/three-dimensional-o-n-model--lean/blob/5cb4ab4b/research/xy-cft/ENTRY.md)。数学来源为 [ddcdecfa 的归一化与唯一性](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/ddcdecfaf71cca2b2dc1d7171638d3cada91c177/research/ising-to-o-n/work/xy-cft/normalization.md#L3-L46)及其实际引用。以下模块相对 [Scaling](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/)。

沿用 `Critical/Definition/Lattice.lean` 的 `IsLatticeField` 和 `NonGaussian/Definition.lean` 的 XY 定义。[共用定义](../../../ONModel3D/QuantumFieldTheory/SpinField/Definition/Scaling.lean)按题面顺序引入 `OrthogonalLaw`、`Scales` 和 `Reconstructs`。[本题定义](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Definition.lean)仅映射导入。

## 全列判据

[Criterion.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Criterion.lean) 的 `full_limit_iff` 已证明全部合取项。固定自由磁化率阈值的同一个全格自由态，格距取所有正实数，探针可变号。未假设阈值相等、全列收敛或共形性。

* `Lattice` 与 `Compact` 将含格胞体积的原场乘以 `varianceUnit`。用 `Mesh.Input.arbitrary_mesh` 在每列中同时抽取场律与混合矩。盒单位下的探针范数在细格距上一致有界且远离零，从而原场探针范数最终为正，方差单位下的每个聚点均非退化。
* `Continuity` 与 `Countable` 对任意向量 Schwartz 测试和有界连续实函数应用介值定理。若两个聚点给出不同读数，其间整个开区间均为聚点读数。由一维投影确定联合场律。
* `Multiplier`、`Ratio`、`Cluster` 与 `Full` 处理任意正单位。乘子逃向无穷时逆向换元违背单位方差，趋零时极限退化。单位方差确定正倍数，原列极限由任意子列再抽取判据恢复。粗格距的可积性单独用格点场的连续性保证。

原生 Lean 单文件严格增量检查通过。用冻结题面的完整类型作 `example`，证明项为 `full_limit_iff ν S hν hS p hp`。原生 `statement` 返回来源 `ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Criterion`、指纹 `2420ac718a1116bf`，无未注册证明洞。含私有导入的闭包不含 `Challenge`，公理只有 `propext`、`Classical.choice`、`Quot.sound`。未运行 Comparator。

## 条件推论

`scaling_of_full_limit` 的目标指纹为 `dcdb3590611dc249`。正在接合伸缩、指数界、已有非高斯子列和重构换元。指数上端需在格点上给出盒和的上极限幂次至少为 $3/2$，入口为 [镜面折叠](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/ddcdecfaf71cca2b2dc1d7171638d3cada91c177/research/ising-to-o-n/work/sector/fold.md)和 [反射下界](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/ddcdecfaf71cca2b2dc1d7171638d3cada91c177/research/ising-to-o-n/work/os/reflection.md)。

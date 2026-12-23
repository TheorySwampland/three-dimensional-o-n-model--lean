# 证明进度

源码根为 [NonGaussian](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/)。下列声明均相对于该根。列为已证的声明通过原生增量检查，只依赖 `propext`、`Classical.choice` 和 `Quot.sound`。

## 已证归约

* [Threshold.State](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Threshold/State.lean) 将题面的自由态阈值和相图中的自由磁化率阈值对齐。
* [Mesh.Normalization](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Mesh/Normalization.lean) 在该态以原系数抽取共同子列，在其上同时得到欧氏极限及重构。
* [Selection](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Selection.lean) 的 `VanishingFourth ν F` 表示每个非负标量测试在第一分量的对角四阶累积量随格距趋零。它蕴含所有子列极限的对角 Wick 等式。[Pairing.Gaussian](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Pairing/Gaussian.lean) 将该等式推广到任意阶有符号向量测试。
* [Reduction](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Reduction.lean) 的 `exists_limit_of_not_vanishing` 从自由态、原归一化和上述趋零命题的否定推出同一条子列上的全部结论。
* [Long.Stage.Result](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Long/Stage/Result.lean) 将该否定归为 `∀ᶠ K : ℝ in atTop, ConeEstimate ν K`。
* [Long.Cone.State.Result](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Long/Cone/State/Result.lean) 的 `cone_estimate` 将锥估计归为单个到达状态的极限 `StateLimit ν η M ρ`，其中 `M` 不依赖 `η`，`ρ < 3`。所需的势核界 `PotentialBound` 已由 [Long.Cone.Close.Bound](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Long/Cone/Close/Bound.lean) 证完。
* [Long.Cone.Close.Result](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Long/Cone/Close/Result.lean) 的 `state_limit` 将 `StateLimit` 归为到达状态上的下列条件：`α > 0`，势 `α G` 的 `Bridged`，终点律 `Ended … h₀`，首个标记的 `Carried … k`，以及 `k` 与 `h₀` 在半径七的球内相等。
* [Long.Cone.Close.Final](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Long/Cone/Close/Final.lean) 的 `exists_limit_of_followed` 已将正式声明的全部结论归为一个命题：在趋零反设下，存在 `M₀`，对所有 `M ≥ M₀` 和 `0 < η < 1/8` 有 `ρ < 3` 使 `Followed ν η M ρ`。它要求到达状态上的 `Bridged`、`Ended`、`Carried`、`Free` 和 `Inner` 共用同一个 `α > 0`。
* [Long.Cone.Full.Region](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Long/Cone/Full/Region.lean) 的 `full` 从 `Ended`、`Carried`、`Free` 和 `Inner` 推出上述相等。

## 已证工具

* [Bridge.Chain.Panel.Limit](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Bridge/Chain/Panel/Limit.lean) 的 `Sequence.add`：固定条普通桥以后再加一条，`joint 1 S 1 - extra k S` 沿滤子趋零。
* [LeeYang.Tilt.Result](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/LeeYang/Tilt/Result.lean)：带正源权重的一点比较，`compare_active`、`compare_site` 含活动点与同点两腿。
* [Bridge.Speed](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Bridge/Speed/)：由二次型比较得到共同时速的抽象代数及壳平均。
* [Bridge.Chain.Signed](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Bridge/Chain/Signed/)：有符号字的删桥、加桥和损失。
* [Bridge.Chain.Lattice](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Bridge/Chain/Lattice/)：`supply` 从共同极限给出格点窗上的实验列。异号标记相接的情形未含。
* [Bridge.Chain.Site](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Bridge/Chain/Site/)：`Regular.exists_numbers` 给出一点处复合腿的数，具半负性、中心性和对称性。尾项的小量未估计。
* [Bridge.Chain.Mirror](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Bridge/Chain/Mirror/)：`free_positive` 给出自由态中双标记的反射正性。
* [Long.Cone.Kernel](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Long/Cone/Kernel/)、[Long.Cone.Walk](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Long/Cone/Walk/)：带势核的矩唯一性、拉普拉斯表示和被杀随机游走的锥势估计。

## 余下缺口

1. 完整格中一次标记的分解，`α > 0`，以及终点附近平均时间的大数律。
2. 有次序的标记在前缀以后的换端与递推，由此得到 `Bridged`、`Carried`、`Free` 和 `Inner`。
3. 前缀以后的小集估计。[Bridge.Chain.Adaptive.Definition](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Bridge/Chain/Adaptive/Definition.lean) 的 `Estimate` 只是陈述，任意适应集的版本没有证明。递推只用到其特例：余路在 `x` 处的时间，乘以前缀使 `x` 处局部读数损失的比例。拟用损失的并集界证明，见[形式化路线](ROUTE.md)。
4. 由前三项得到 `Followed`，代入 `exists_limit_of_followed`。正式声明 `exists_non_gaussian_xy_limit` 尚未完成。

## 接续

* 磁链公式、有序时间极限和锥势按[形式化路线](ROUTE.md)推进，不走原稿的一粒子空间与对易子。该页是推导，不算已证结论。
* 沿用仓根 Lake 工程和 `lean-toolchain` 固定版本。复用现有 `.lake/build/lib/lean` 下的依赖和模块缓存，按导入顺序只增量检查改动文件。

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
* [Long.Cone.Close.Final](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Long/Cone/Close/Final.lean) 的 `exists_limit_of_followed` 已将正式声明的全部结论归为一个命题：在趋零反设下，存在 `M₀`，对所有 `M ≥ M₀` 和 `0 < η < 1/8` 有 `ρ < 3` 使 `Followed ν η M ρ`。它要求盒足够大的到达状态上的 `Bridged`、`Ended`、`Carried`、`Free` 和 `Inner` 共用同一个 `α > 0`。
* [Long.Cone.Order.Followed](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Long/Cone/Order/Followed.lean) 的 `followed_of_supplied` 将 `Followed` 归为局部输入 `Supplied`。有次序标记的换端与递推，以及 `Bridged`、`Ended`、`Carried`、`Inner` 均已由此得到。格子盒可要求任何对充分大的盒成立的条件，见 `State.Demand` 与 `Arrival.Wide`。
* [Long.Cone.Full.Region](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Long/Cone/Full/Region.lean) 的 `full` 从 `Ended`、`Carried`、`Free` 和 `Inner` 推出上述相等。

## 已证工具

* [Bridge.Chain.Panel.Limit](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Bridge/Chain/Panel/Limit.lean) 的 `Sequence.add`：固定条普通桥以后再加一条，`joint 1 S 1 - extra k S` 沿滤子趋零。
* [LeeYang.Tilt.Result](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/LeeYang/Tilt/Result.lean)：带正源权重的一点比较，`compare_active`、`compare_site` 含活动点与同点两腿。
* [Bridge.Speed](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Bridge/Speed/)：由二次型比较得到共同时速的抽象代数及壳平均。
* [Bridge.Chain.Signed](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Bridge/Chain/Signed/)：有符号字的删桥、加桥和损失。
* [Bridge.Chain.Lattice](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Bridge/Chain/Lattice/)：`supply` 从共同极限给出格点窗上的实验列。异号标记相接的情形未含。
* [Bridge.Chain.Site](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Bridge/Chain/Site/)：`Regular.exists_numbers` 给出一点处复合腿的数，具半负性、中心性和对称性。尾项的小量未估计。
* [Bridge.Chain.Mirror](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Bridge/Chain/Mirror/)：`free_positive` 给出自由态中双标记的反射正性。
* [LeeYang.Pole.Fifth](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/LeeYang/Pole/Fifth.lean) 与 [Bridge.Chain.Pairs](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Bridge/Chain/Pairs.lean)：沿任意弱的外腿，双链质量的平均损失不超过两倍方差乘以单链损失。它并入 `Margin.fine`，使任意到达状态的四阶缺额趋零。
* [Bridge.Chain.Adaptive](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Bridge/Chain/Adaptive/)：小胞时间的高次矩、近腿比较、短辅助偶极和受损点的平均体积。
* [Long.Cone.Kernel](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Long/Cone/Kernel/)、[Long.Cone.Walk](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Long/Cone/Walk/)：带势核的矩唯一性、拉普拉斯表示和被杀随机游走的锥势估计。

## 余下缺口

1. 完整格中一次标记的分解，`α > 0`，以及终点附近平均时间的大数律。[Bridge.Chain.Local](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Bridge/Chain/Local/) 已有带一动点的字的标度极限、壳平均和对称窗上的秩一形式，后者仍以时间极限、反射正性和单标记的正性为假设。
2. 格点上的单标记公式 `Free`，以及半径 `S.q` 下局部读数的 L¹ 极限。
3. 前缀以后的小集估计，即 [Long.Cone.Calm.Chosen](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Long/Cone/Calm/Chosen.lean) 中的 `Chosen`：由前缀选出且平均体积小的点集，在余路中的时间趋零，起点或终点可为活动点。推导见[前缀以后的小集](ADAPTIVE.md)。`Chosen.calm` 已由此给出 `Calm`，所需的各项界和局部读数损失见 [Long.Cone.Calm.Quiet](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Long/Cone/Calm/Quiet.lean) 与 [Long.Cone.Calm.Middle](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Long/Cone/Calm/Middle.lean)。
4. 由前三项得到 `Supplied`，再经 `followed_of_supplied` 与 `exists_limit_of_followed` 得到正式声明。`exists_non_gaussian_xy_limit` 尚未完成。

## 接续

* 磁链公式、有序时间极限和锥势按[形式化路线](ROUTE.md)推进，不走原稿的一粒子空间与对易子。该页是推导，不算已证结论。
* 沿用仓根 Lake 工程和 `lean-toolchain` 固定版本。复用现有 `.lake/build/lib/lean` 下的依赖和模块缓存，按导入顺序只增量检查改动文件。

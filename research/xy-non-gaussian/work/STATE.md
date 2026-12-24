# 证明进度

**正式声明 `exists_non_gaussian_xy_limit` 已证**，见 [Result](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Result.lean)。陈述与题面逐字相同，公理只有 `propext`、`Classical.choice` 和 `Quot.sound`。

源码根为 [NonGaussian](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/)。下列声明均相对于该根。

## 归约链

* [Threshold.State](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Threshold/State.lean) 将题面的自由态阈值和相图中的自由磁化率阈值对齐。
* [Mesh.Normalization](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Mesh/Normalization.lean) 在该态以原系数抽取共同子列，在其上同时得到欧氏极限及重构。
* [Selection](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Selection.lean) 的 `VanishingFourth ν F` 表示每个非负标量测试在第一分量的对角四阶累积量随格距趋零。[Pairing.Gaussian](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Pairing/Gaussian.lean) 将由此得到的 Wick 等式推广到任意阶有符号向量测试。
* [Reduction](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Reduction.lean) 的 `exists_limit_of_not_vanishing` 从该命题的否定推出同一条子列上的全部结论。
* [Height.Contradiction](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Height/Contradiction.lean) 与 [Long.Stage.Result](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Long/Stage/Result.lean) 将该否定归为锥估计 `ConeEstimate`。
* [Long.Cone.State.Result](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Long/Cone/State/Result.lean) 的 `cone_estimate` 将锥估计归为单个到达状态的极限 `StateLimit`。
* [Long.Cone.Close.Final](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Long/Cone/Close/Final.lean) 的 `exists_limit_of_followed` 将全部结论归为 `Followed`：到达状态上的读数服从同一个势。
* [Long.Cone.Order.Followed](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Long/Cone/Order/Followed.lean) 将 `Followed` 归为局部输入 `Supplied`。
* [Long.Cone.Local.Result](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Long/Cone/Local/Result.lean) 的 `supplied_of_calm` 将 `Supplied` 归为标记时间的 `Calm`。
* [Long.Cone.Calm.Free](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Long/Cone/Calm/Free.lean) 的 `still_free` 和 [Long.Cone.Calm.Result](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Long/Cone/Calm/Result.lean) 的 `ways_state` 给出所需的全部 `Calm`。

## 主要工具

* [LeeYang.Tilt.Result](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/LeeYang/Tilt/Result.lean)：带正源权重的一点比较。[LeeYang.Pole.Fifth](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/LeeYang/Pole/Fifth.lean)：沿弱外腿的五阶不等式。
* [Bridge.Chain.Local](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Bridge/Chain/Local/)：带一动点的字的标度极限，一次标记的秩一分解和常数的正性。
* [Bridge.Chain.Mirror](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Bridge/Chain/Mirror/)：自由态中双标记的反射正性。
* [Bridge.Chain.Adaptive](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Bridge/Chain/Adaptive/) 与 [Long.Cone.Calm](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Long/Cone/Calm/)：前缀以后所选小集上的时间，推导见[前缀以后的小集](ADAPTIVE.md)。
* [Long.Cone.Order](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Long/Cone/Order/)：有次序标记的换端与递推。[Long.Cone.Full](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Long/Cone/Full/)：首个标记与终点的律相等。
* [Long.Cone.Kernel](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Long/Cone/Kernel/)、[Long.Cone.Walk](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Long/Cone/Walk/)：带势核与被杀随机游走的锥势估计。

## 维护

* 整体思路见[形式化路线](ROUTE.md)。它不走原稿的一粒子空间与对易子。
* 沿用仓根 Lake 工程和 `lean-toolchain` 固定版本。复用 `.lake/build/lib/lean` 下的依赖和模块缓存，按导入顺序只增量检查改动文件。

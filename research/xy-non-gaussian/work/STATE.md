# 证明进度

源码根为 [NonGaussian](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/)。下列声明均相对于该根。

## 已证归约

* [Threshold.State](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Threshold/State.lean) 将题面的自由态阈值和相图中的自由磁化率阈值对齐。
* [Mesh.Normalization](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Mesh/Normalization.lean) 在该态以原系数抽取共同子列，在其上同时得到欧氏极限及重构。
* [Selection](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Selection.lean) 的 `VanishingFourth ν F` 表示每个非负标量测试在第一分量的对角四阶累积量随格距趋零。它蕴含所有子列极限的对角 Wick 等式。[Pairing.Gaussian](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Pairing/Gaussian.lean) 将该等式推广到任意阶有符号向量测试。
* [Reduction](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Reduction.lean) 的 `exists_limit_of_not_vanishing` 从自由态、原归一化和上述趋零命题的否定推出同一条子列上的全部结论。

## 待证步骤

须在实际格点模型上排除 `VanishingFourth`。外层需要二荷盒和与单臂估计。内层需要在同一份有限盒普通桥上证明首越下界和长短两类区间的保留率上界。[Budget.Integral](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Budget/Integral.lean) 已证符合这些条件的质量界互相矛盾。正式存在性声明尚未完成。

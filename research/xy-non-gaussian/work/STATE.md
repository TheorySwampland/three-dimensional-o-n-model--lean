# 证明进度

源码根为 [NonGaussian](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/)。下列声明均相对于该根。

## 已证归约

* [Threshold.State](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Threshold/State.lean) 将题面的自由态阈值和相图中的自由磁化率阈值对齐。
* [Mesh.Normalization](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Mesh/Normalization.lean) 在该态以原系数抽取共同子列，在其上同时得到欧氏极限及重构。
* [Selection](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Selection.lean) 的 `VanishingFourth ν F` 表示每个非负标量测试在第一分量的对角四阶累积量随格距趋零。它蕴含所有子列极限的对角 Wick 等式。[Pairing.Gaussian](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Pairing/Gaussian.lean) 将该等式推广到任意阶有符号向量测试。
* [Reduction](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Reduction.lean) 的 `exists_limit_of_not_vanishing` 从自由态、原归一化和上述趋零命题的否定推出同一条子列上的全部结论。

## 当前停点

* `Harmonic.Spectrum.Result` 的 `Harmonic.Spectrum.representation` 在同一联合极限上给出一荷、二荷的正质量谱表示。
* [Panel.Erase](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Bridge/Chain/Panel/Erase.lean) 的 `Sequence.erase`：删去固定条普通桥后，二荷读数的平均损失趋零。
* [Panel.Limit](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Bridge/Chain/Panel/Limit.lean) 的 `Sequence.add`：固定条普通桥以后再加一条，`joint 1 S 1 - extra k S` 沿滤子趋零。原生增量检查通过，只依赖标准三公理。

## 接续

1. 余下从自由态、原归一化与 `VanishingFourth` 反设推出 `∀ᶠ K : ℝ in atTop, Long.Stage.ConeEstimate ν K`，再接 `Long.Stage.all_long`、`Height.contradiction`、`exists_limit_of_not_vanishing`。正式声明 `exists_non_gaussian_xy_limit` 尚未完成。
2. 磁链公式、有序时间极限和锥势按[形式化路线](ROUTE.md)推进，不走原稿的一粒子空间与对易子。该页是待核对的推导，不算已证结论。
3. 沿用仓根 Lake 工程和 `lean-toolchain` 固定版本。复用现有 `.lake/build/lib/lean` 下的依赖和模块缓存，按导入顺序只增量检查改动文件。

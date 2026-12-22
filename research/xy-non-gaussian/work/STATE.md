# 证明进度

源码根为 [NonGaussian](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/)。下列声明均相对于该根。

## 已证归约

* [Threshold.State](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Threshold/State.lean) 将题面的自由态阈值和相图中的自由磁化率阈值对齐。
* [Mesh.Normalization](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Mesh/Normalization.lean) 在该态以原系数抽取共同子列，在其上同时得到欧氏极限及重构。
* [Selection](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Selection.lean) 的 `VanishingFourth ν F` 表示每个非负标量测试在第一分量的对角四阶累积量随格距趋零。它蕴含所有子列极限的对角 Wick 等式。[Pairing.Gaussian](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Pairing/Gaussian.lean) 将该等式推广到任意阶有符号向量测试。
* [Reduction](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Reduction.lean) 的 `exists_limit_of_not_vanishing` 从自由态、原归一化和上述趋零命题的否定推出同一条子列上的全部结论。

## 当前停点

* `Harmonic.Spectrum.Result` 的 `Harmonic.Spectrum.representation` 在同一联合极限上给出一荷、二荷的正质量谱表示。
* [Panel.Erase](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Bridge/Chain/Panel/Erase.lean)（`1fbe32f`）的 `Bridge.Chain.Panel.Sequence.erase` 在 `Trial` 的方差归一化及 `Sequence` 的二链质量趋一、单链时间矩和真空读数上界下，证明删去固定条普通桥后，二荷读数的平均损失趋零。
* [Panel.Lower](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Bridge/Chain/Panel/Lower.lean)（`f8ff750`）的 `Trial.portion_lower` 已给出再加一条桥时的有限盒下界。两批均通过原生逐文件增量检查，所查入口只依赖标准三公理。无在编或待验文件。

## 接续

1. 同时导入 `Bridge.Chain.Panel.Erase` 与 `Bridge.Chain.Panel.Lower`。下一条要证 `Sequence A f` 下每个固定 `k, S` 的 `(A i).joint 1 S 1 - (A i).extra k S` 沿 `f` 趋零。可复用 `Trial.extra_bound`、`Trial.portion_lower`、`Trial.cleared_error`、`Trial.formula` 和 `Sequence.discard`。再将这些假设接回实际格点窗。
2. 余下主线为磁链公式、有序时间极限及锥势界。仍须从自由态、原归一化与 `VanishingFourth` 反设推出 `∀ᶠ K : ℝ in atTop, Long.Stage.ConeEstimate ν K`，再接 `Long.Stage.all_long`、`Height.contradiction`、`exists_limit_of_not_vanishing`。正式声明 `exists_non_gaussian_xy_limit` 尚未完成。
3. 沿用仓根 Lake 工程和 `lean-toolchain` 固定版本。复用现有 `.lake/build/lib/lean` 下的依赖和模块缓存，按导入顺序只增量检查改动文件。

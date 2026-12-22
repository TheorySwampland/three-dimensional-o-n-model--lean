# 三维 XY 的非高斯标度子列

[研究稿与版本](input/README.md) · [证明进度](work/STATE.md) · [临界自旋场](../critical-spin-field/ENTRY.md)

## 命题

考虑三维最近邻、零场、铁磁 XY 模型。在自由磁化率阈值 $\beta_\chi$ 的全格自由态上，令 $G(x)$ 为自旋点积的二点函数，$X_n$ 为其在 $[-n,n]^3$ 中的和。格距 $0<a\le 1$ 时取 $n=\lfloor 1/a\rfloor$，所有分量用同一系数 $(n^3X_n)^{-1/2}$。

目标是证明存在一条严格递减到零的格距序列，使向量磁场在其上依律和全混合矩收敛。极限有非高斯边缘分布。该极限的 OS 重构给出同一组 Wightman 分布，每个分量的二点函数非零，四点函数违反 Wick 分解。

同一子列还须适用于每个固定单位方向和任意四个非零非负实 Schwartz 测试。将负四阶累积量除以四个二阶范数之积，要求分母在充分小格距下为正，比值在该子列上收敛到严格正的极限，且对全部正格距取右上极限时为正。

## 入口

[定义](../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Definition.lean)沿用仓根 Lake 工程与临界场的联合极限。目标声明为 `QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.exists_non_gaussian_xy_limit`。阈值取自由磁化率首次发散处，只用已证的单向比较，不预设它和体磁化起点相等。

在 [NonGaussian](../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/) 中按模块增量检查。核对实际声明及导入来源，证明只使用 `propext`、`Classical.choice` 和 `Quot.sound`。

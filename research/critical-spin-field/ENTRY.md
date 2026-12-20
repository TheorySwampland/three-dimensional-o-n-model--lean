# 三维 $O(N)$ 模型的临界自旋场

[原命题与研究稿](input/README.md) · [证明进度](work/STATE.md) · [临界态](../critical-state/ENTRY.md) · [相图](../phase-diagram/ENTRY.md)

## 目标

任取正整数 $N$，在体磁化起点构造平移不变、内部正交不变的纯 Gibbs 态，用一个正标量归一化函数同时定标所有自旋分量。证明下列两项。

1. 任给趋零的格距序列，能再抽出一条所有分量共用的子列，使向量场在 Schwartz 强对偶上依律收敛、全部混合矩收敛。每个分量的每个非零实标量测试都有正的极限方差。极限的联合 OS 数据与 Wightman 分布由同一组全纯核逐个分量词联系。
2. 至少有一条格距列使所有分量的 Wightman 二点分布都非零。纯接触的欧氏二点项本身不足以给出这一步。

两项共用同一格点态、正归一化函数和格点场。保留第一项按指定格距抽取的能力，供日后按四阶估计选择尺度。全体 Gibbs 态唯一、不同临界阈值相等、非高斯性都不作为本题前提。

## 证明

只形式化[已有数学论证](input/README.md#argument)。先查相同或更强的已证结论。已有定理能覆盖的情形只做必要的类型转换和接口衔接。若缺少实质数学论证，记录所需命题和确切量词并交给研究端，继续有既定来源的部分。单分量优先复用 Ising 的全格距极限与任意非零弱极限的重构，不再另作标量推导。

共用仓根的 Lake 项目。在 [Critical](../../ONModel3D/QuantumFieldTheory/SpinField/Critical/) 中写证明，直接导入[题面定义](../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Definition.lean)。在[现有抽样](../../ONModel3D/QuantumFieldTheory/SpinField/OrderedPhase/Sampling.lean)和[格点场](../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Lattice.lean)的基础上处理临界定标。临界态、相图和有序相仅引用已完成的结果。

先查已有声明及其实际假设，按模块运行 `lake build +模块名:olean`。核对原名定理的完整类型、导入来源和公理，使用 `propext`、`Classical.choice`、`Quot.sound` 三项标准公理。按可独立复核的批次提交本任务文件。

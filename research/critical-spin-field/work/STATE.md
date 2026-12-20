# 临界自旋场的证明进度

主命题待证。对任意正整数 $N$，固定[自发磁化起点](../../../ONModel3D/Definition.lean)的同一个临界纯态、正归一化函数和向量场。任意给定的消失网格要有全部分量共用的严格子列，得到[非退化欧氏极限](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Definition/Moment.lean)、全混合矩及联合 OS 性质。另须至少一列在同一极限上给出二点非零的联合 Wightman 重构。

## 格点场

* [Lattice](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Lattice.lean) 的 `exists_unique_latticeField` 对任意正单位给出唯一的[题面场](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Definition/Lattice.lean)。取 $R=1/a$ 和零中心，对已有的强对偶格点和做标量乘法。每个格距下映射连续，求和恒等式逐构型、逐测试成立。
* `IsLatticeField.integrable` 证明任意自旋律在每个格距下的任意连续实值场观测都可积。`integrable_product` 和 `mixedMoment_map` 给出全混合矩及其自旋积分公式。`integral_zero` 证明平移不变且磁化为零时所有向量测试的均值均为零。

## 接续

* 由连续半范数控制的二阶矩界，在各分量的 Hermite 编码乘积中一次抽取子列。还需将高阶矩界传到混合矩，并逐非零实窗证明方差严格为正。
* 临界纯态的构造、与网格无关的方差单位及其一致估计、联合 OS 性质和多标签重构仍待证。推导临界态时取体磁化起点，不预设不同临界阈值相等或全体 Gibbs 态唯一。

## 核验

在仓根的同一 Lake 工程按模块增量构建。已核 `Lattice` 的存在唯一性、可积性、矩公式和中心化定理仅用 `propext`、`Classical.choice`、`Quot.sound`。

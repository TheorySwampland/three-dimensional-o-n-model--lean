# 三维 $O(N)$ 模型的相图与红外极限

[两条目标与数学来源](input/README.md) · [进度](work/STATE.md) · [临界态](../critical-state/ENTRY.md) · [检索与复用 Ising 定理](../../README.md#reusing-ising-proofs)

## 任务

对任意正整数 $N$，形式化齐次纯相的分类、唯一的有序温区和有序态的红外极限。直接使用[相与磁化](../../ONModel3D/Definition/Phase.lean)和[同一向量场的联合收敛](../../ONModel3D/QuantumFieldTheory/SpinField/Definition.lean)。

相图证明放在 `ONModel3D/StatisticalMechanics/PhaseDiagram/`。红外证明与[横向场定义](../../ONModel3D/QuantumFieldTheory/SpinField/OrderedPhase/Definition.lean)同目录。两个主题共用仓根的 Lake 项目及已有临界态引理。

## 接续

先检索已有证明和更强定理，特别是单分量的 Ising 结果。可做必要的类型转换、等价改写和已有推导所需的 Lean 引理。遇到没有数学出处的关键步骤，记录精确缺口并交给研究端。

只将已有论证形式化。可继续处理独立且有来源的步骤。只把满足[完整题面](input/README.md)的定理列为交付结果。

在根目录按模块增量构建，核对完整类型与公理。按可独立复核的阶段提交，并在进度页保留证明入口和未完成的部分。

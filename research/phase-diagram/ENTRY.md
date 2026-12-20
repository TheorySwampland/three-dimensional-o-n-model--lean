# 三维 $O(N)$ 模型的相图与红外极限

[两条目标与数学来源](input/README.md) · [覆盖范围](work/COVERAGE.md) · [证明进度](work/STATE.md) · [临界态](../critical-state/ENTRY.md) · [检索与复用 Ising 定理](../../README.md#reusing-ising-proofs)

## 任务

对任意正整数 $N$，形式化齐次纯相的分类、唯一的有序温区和有序态的红外极限。直接使用[相与磁化](../../ONModel3D/Definition/Phase.lean)和[同一向量场的联合收敛](../../ONModel3D/QuantumFieldTheory/SpinField/Definition.lean)。

相图证明放在 `ONModel3D/StatisticalMechanics/PhaseDiagram/`。红外证明与[横向场定义](../../ONModel3D/QuantumFieldTheory/SpinField/OrderedPhase/Definition.lean)同目录。两个主题共用仓根的 Lake 项目及已有临界态引理。

## 证明复用

先对照[覆盖范围](work/COVERAGE.md)、[已有论证](input/README.md#research-arguments)和目标量词。查找能直接应用的结论或更强的定理，尤其注意单分量与 Ising 的对应。对于常用的概率、遍历论和分析工具，优先查本仓、固定版 Mathlib、[Ising 声明索引](../../README.md#reusing-ising-proofs)和 GitHub 上的 Lean 库。索引覆盖 Ising 开发版，固定版和本仓声明还要查实际源码。

检索命中后，对照假设、归一化、极限顺序和共同见证，在实际导入环境用 `#check @<声明全名>` 和 `#print axioms <声明全名>` 核对。引用外部实现时保留出处和版本，核查许可证与工具链兼容性。缺少实质数学论证时，记录准确的缺口，交给研究端。形式化工作可以继续处理类型转换和已有推导的独立步骤。

## 并行与验收

可以将独立的引理、构造或库检索交给子代理。分工时写清已有论证的位置、目标声明、依赖和各自负责的文件。主端负责公共接口、合并及最终验收。多路写作共用一个 Lake 工程，按依赖顺序调度编译，避免多端同时重建同一批模块。

在仓根按模块运行 `lake build +<模块名>:olean`，再检查受影响的下游。按可独立核对的批次提交各自的改动，交付时注明提交、声明全名、检查范围与缺口。只有符合[完整题面](input/README.md)的结论才计入对应的完成项。

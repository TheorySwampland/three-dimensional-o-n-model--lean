# 三维 $O(N)$ 模型的临界态

[目标与输入](input/README.md) · [证明进度](work/STATE.md) · [格点模型](../../ONModel3D/Definition.lean) · [检索与复用 Ising 定理](../../README.md#reusing-ising-proofs)

## 目标

对任意正整数 $N$，在自发磁化的起点证明两条命题。

1. 固定观察位置，零外场自由立方盒沿全部整数半径收敛到唯一的无限体积律。
2. 这个极限平移不变，并且是全体临界 Gibbs 态中唯一的态。比较对象无需对称性或有限体积逼近假设。

## 固定中心的维数范围

本轮接第一题的[原声明](https://github.com/ACACIA0047/constructive-qft-comparator/blob/4657b363fac6250829916cfd0125825c4f2b8139/QFTModel/ONModel3D/StatisticalMechanics/Challenge.lean#L10-L14)。在 `QFTModel.ONModel3D.StatisticalMechanics.FixedCenter` 中，沿用[大分量数版本](../../ONModel3D/StatisticalMechanics/FixedCenter/Large/Result.lean)的两个结论，把分量数假设从 `852 ≤ N.val` 放宽到 `12 ≤ N.val`。

* 对每个 $\beta>0$ 且 $m_*(\beta)=0$，证明 `IsFreeBoundaryState β (isotropicState N β)`。
* 在 `criticalBeta N` 直接给出 `∃! ν : ProbabilityMeasure (SpinConfiguration N), IsFreeBoundaryState (criticalBeta N) ν`。用原题加上述分量数条件核验。固定原点，沿全部整数半径取极限。[小分量数版本](../../ONModel3D/StatisticalMechanics/FixedCenter/Result.lean)和原大分量数版本继续可用。$5\le N\le11$ 与任意临界 Gibbs 态唯一性仍是独立缺口。

题源为[固定中心的研究稿索引](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/d12c2c922c69cd7eb417db030a7c819adec35f19/research/phase-diagram/README.md#L194-L201)及[双重方差缺口](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/d12c2c922c69cd7eb417db030a7c819adec35f19/research/phase-diagram/work/center/deficit.md)的结论和末段。按实际引用接[易平面压强](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/d12c2c922c69cd7eb417db030a7c819adec35f19/research/phase-diagram/work/center/easy.md)、[两平面交换](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/d12c2c922c69cd7eb417db030a7c819adec35f19/research/phase-diagram/work/center/exchange.md)、[二值探针](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/d12c2c922c69cd7eb417db030a7c819adec35f19/research/phase-diagram/work/center/probe.md)、[平方根界](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/d12c2c922c69cd7eb417db030a7c819adec35f19/research/phase-diagram/work/center/precision.md)、[两点二次谐波](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/d12c2c922c69cd7eb417db030a7c819adec35f19/research/phase-diagram/work/center/product.md)和[逐点撤去记录](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/d12c2c922c69cd7eb417db030a7c819adec35f19/research/phase-diagram/work/center/leave.md)。中间的分量数界无需另设题面。居中长方体的推广也不作为本轮验收条件。

主要落点是 `ONModel3D/StatisticalMechanics/FixedCenter/`。先对照[原证明](work/large.md)、[自由柱到立方盒](../../ONModel3D/StatisticalMechanics/FixedCenter/Large/Closure.lean)和[割线判据](../../ONModel3D/StatisticalMechanics/Prism/SamplingCriterion.lean)，辨明哪些步骤用到了原来的平面数。按[证明复用](../phase-diagram/ENTRY.md#证明复用)协调相关实现。

## 证明

只形式化已给出的数学论证。先查同一目标和更强结论，再决定需要补哪些定义转换。单分量由现有 Ising 临界态定理和模型等价得到。若有实质数学缺口，在进度中列出缺失的命题和已知前提，交给研究端，继续其他已有论证。

整仓共用根目录的 Lake 项目。正式源码写在 `ONModel3D/StatisticalMechanics/`，按数学对象组织。题面中的定理名、命名空间、量词与结论保留。只导入定义和已证结果。保留完整目标。

在仓根用 `lake build +模块名:olean` 增量检查。主定理交付时核对完整声明、来源模块和公理，允许标准三项 `propext`、`Classical.choice`、`Quot.sound`。分批提交本任务的改动，同步更新进度。

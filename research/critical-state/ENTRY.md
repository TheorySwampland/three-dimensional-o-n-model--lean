# 三维 $O(N)$ 模型的临界态

[目标与输入](input/README.md) · [证明进度](work/STATE.md) · [格点模型](../../ONModel3D/Definition.lean) · [检索与复用 Ising 定理](../../README.md#reusing-ising-proofs)

## 目标

对任意正整数 $N$，在自发磁化的起点证明两条命题。

1. 固定观察位置，零外场自由立方盒沿全部整数半径收敛到唯一的无限体积律。
2. 这个极限平移不变，并且是全体临界 Gibbs 态中唯一的态。比较对象无需对称性或有限体积逼近假设。

## 固定中心的维数范围

第一题沿用[全分量数声明](https://github.com/ACACIA0047/constructive-qft--comparator/blob/4657b363fac6250829916cfd0125825c4f2b8139/QFTModel/ONModel3D/StatisticalMechanics/Challenge.lean#L10-L14)。已有证明覆盖 [`N.val ≤ 4`](../../ONModel3D/StatisticalMechanics/FixedCenter/Result.lean) 和 [`12 ≤ N.val`](../../ONModel3D/StatisticalMechanics/FixedCenter/Moderate/Result.lean)。[五平面研究稿](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/a1e1c086212e65f56a64230df8893e825b07c0ee/research/phase-diagram/work/centerstep/center.md#L3-L13)将范围推进到 `10 ≤ N.val`，新增的 $N=10,11$ 已在[五平面定理](../../ONModel3D/StatisticalMechanics/FixedCenter/Five/Result.lean#L16-L24)中验收。四平面候选证明新增 $N=8,9$，$5\le N\le7$ 尚待解决。

在 `QFTModel.ONModel3D.StatisticalMechanics.FixedCenter` 中已交付[两条完整声明](input/README.md#five-orthogonal-planes)。固定任意 $\beta>0$ 且 $m_*(\beta)=0$，证明普通自由立方盒在原点的任意固定有限窗上沿全部整数半径收敛到 `isotropicState N β`。在 `criticalBeta N` 核对原题，只增加 `10 ≤ N.val`。保留既有版本，分别核对 $N=10$ 和 $N=11$ 的实例。第二题的任意外界唯一性单独处理。

主要落点为 `ONModel3D/StatisticalMechanics/FixedCenter/`。从[依赖索引 G12–G16](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/a1e1c086212e65f56a64230df8893e825b07c0ee/research/phase-diagram/RESULT.md#L176-L180)及[五平面递推](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/a1e1c086212e65f56a64230df8893e825b07c0ee/research/phase-diagram/work/centerstep/center.md#L64-L79)查起。[六平面论证](work/moderate.md)的 [`rateStep`](../../ONModel3D/StatisticalMechanics/FixedCenter/Moderate/Closure/Result.lean) 用到了 `12 ≤ N.val`。优先对照 [`RateStep`](../../ONModel3D/StatisticalMechanics/FixedCenter/Moderate/Statement.lean#L142-L145) 和 [`free_of_step`](../../ONModel3D/StatisticalMechanics/FixedCenter/Moderate/Closure/Section.lean#L60-L64) 的输入，复用下游自由柱和半步采样。化学势的中间估计及有界长宽比的长方体推广不另设题面。按[证明复用](../phase-diagram/ENTRY.md#证明复用)协调相关实现。

## 四张正交平面

在磁化率发散集合上四条声明交付后，接[四平面论证](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/22718a69922430bf665ac1f8c201b8911949693b/research/phase-diagram/work/centerstep/move.md#L3-L14)。原第一题不改，新增范围是 $N=8,9$。按[两条原型](input/README.md#four-orthogonal-planes)分别核验一般零磁化点与体磁化起点，先复用已证的五平面下游。主要落点 `ONModel3D/StatisticalMechanics/FixedCenter/Four/`。保留既有定理，相关共用实现可按需复用。长方盒推广只在题源标明。

## 证明

只形式化已给出的数学论证。先查同一目标和更强结论，再决定需要补哪些定义转换。单分量由现有 Ising 临界态定理和模型等价得到。若有实质数学缺口，在进度中列出缺失的命题和已知前提，交给研究端，继续其他已有论证。

整仓共用根目录的 Lake 项目。正式源码写在 `ONModel3D/StatisticalMechanics/`，按数学对象组织。题面中的定理名、命名空间、量词与结论保留。只导入定义和已证结果。保留完整目标。

在仓根用 `lake build +模块名:olean` 增量检查。主定理交付时核对完整声明、来源模块和公理，允许标准三项 `propext`、`Classical.choice`、`Quot.sound`。分批提交本任务的改动，同步更新进度。

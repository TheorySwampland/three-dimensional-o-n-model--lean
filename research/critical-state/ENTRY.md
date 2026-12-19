# 三维 $O(N)$ 模型的临界态

[目标与输入](input/README.md) · [证明进度](work/STATE.md) · [格点模型](../../ONModel3D/Definition.lean) · [检索与复用 Ising 定理](../../README.md#reusing-ising-proofs)

## 目标

对任意正整数 $N$，在自发磁化的起点证明两条命题。

1. 固定观察位置，零外场自由立方盒沿全部整数半径收敛到唯一的无限体积律。
2. 这个极限平移不变，并且是全体临界 Gibbs 态中唯一的态。比较对象无需对称性或有限体积逼近假设。

## 证明

整仓共用根目录的 Lake 项目。正式源码写在 `ONModel3D/StatisticalMechanics/`，按数学对象组织。题面中的定理名、命名空间、量词与结论保留。只导入定义和已证结果。研究稿尚未覆盖的情形记入进度，按已证范围写成引理，保留完整目标。

优先寻找可以直接复用的定理。在仓根用 `lake build +模块名:olean` 增量检查。主定理交付时核对完整声明、来源模块和公理，允许标准三项 `propext`、`Classical.choice`、`Quot.sound`。分批提交本任务的改动，同步更新进度。

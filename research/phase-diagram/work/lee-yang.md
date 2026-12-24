# 有限图的 Lee–Yang 无零区

[Partition](../../../ONModel3D/StatisticalMechanics/LeeYang/Partition.lean) 的 `QFTModel.ONModel3D.StatisticalMechanics.LeeYang.partition_ne_zero` 按原量词证明相图第 46 行。题面固定在公开仓 `constructive-qft-comparator` 的 `e769ab6dff60597937133870caa45190b661c19d`，声明指纹 `523f8e95fbb76224`。[Definition](../../../ONModel3D/StatisticalMechanics/LeeYang/Definition.lean) 与题面逐字相同，只调整导入路径。

第 52 行的协方差界是另一结论，仍在 [Result](../../../ONModel3D/StatisticalMechanics/LeeYang/Result.lean)。

## 证明

记轴向分量 $X_i=e\cdot s_i$，横向分量 $V_i\in e^\perp$，$X_i^2+|V_i|^2=1$。旋转把 $e$ 送到坐标轴 $a$，以下在该坐标系写。

1. **平方相互作用。** 设 $s_i\ge0$，横向向量族 $c_{l,i}$ 满足 $|\sum_l w_l c_{l,i}|\le s_i$（$|w|\le1$）。在作用量中加入
   $$\Big(\sum_i s_iX_i\Big)^2+\sum_l\Big(\sum_i c_{l,i}\cdot V_i\Big)^2$$
   保持稳定逼近。这由 [Stable](../../../ONModel3D/StatisticalMechanics/LeeYang/Stable.lean) 的 `Stable.evolve` 直接给出，见 [Operator](../../../ONModel3D/StatisticalMechanics/LeeYang/Operator.lean) 的 `Admits.square`。
2. **任意横向算子。** 若 $\lVert L\rVert\le J$，$J>0$，则 $L/J$ 可经两倍维数的空间分解。取标准正交基 $f_l$ 和
   $$p_l=\sqrt{J/2}\,f_l,\quad p'_l=0,\qquad q_l=\frac{\sqrt{J/2}}J L^*f_l,\quad \sum_l(q'_l\cdot z)^2=\frac J2|z|^2-\frac{|Lz|^2}{2J}.$$
   于是两族向量的平方和都恰为 $\frac J2|\cdot|^2$，交叉和的二倍为 $V_u\cdot LV_v$。对端点 $u,v$ 用第 1 步，平方项合成常数 $J$，余下正是 $JX_uX_v+V_u\cdot LV_v$。取等 $\lVert L\rVert=J$ 无须另作逼近，$J=0$ 时 $L=0$。见 [Dilation](../../../ONModel3D/StatisticalMechanics/LeeYang/Dilation.lean) 的 `exists_dilation` 和 [Frame](../../../ONModel3D/StatisticalMechanics/LeeYang/Frame.lean) 的 `Admits.bond`。
3. **正半定惩罚。** $\lVert A\rVert I-A$ 正半定，写成平方和后用第 1 步，得到 $\lVert A\rVert-V\cdot AV$。不要求 $A$ 对角，见 `Admits.penalty`。
4. **复源。** 逼近多项式 $P_m$ 在实点 $x$ 的全部导数有共同上界且逐个收敛，故沿复方向的 Taylor 级数在任意圆盘上一致收敛到球面积分，见 [Taylor](../../../ONModel3D/StatisticalMechanics/LeeYang/Taylor.lean)。锥条件 $\lVert q_i\rVert<\operatorname{Re}h_i$ 说明源的虚部 $v$ 在开锥内，`nonzero_tube` 给出 $P_m\ne0$。
5. **取极限。** 整函数在开集内无零点、在每个圆盘上一致收敛且极限不恒为零，则极限在该开集内无零点。证明只用孤立零点与最大模原理，见 [Nonvanishing](../../../ONModel3D/StatisticalMechanics/LeeYang/Nonvanishing.lean) 的 `limit_ne_zero`。先沿 $x+tv$ 从 $t=0$ 的正积分到 $t=\mathrm i$，再沿 $x+\mathrm iv+tk$ 从 $t=0$ 到 $t=1$ 补上 $\operatorname{Im}h_i$，见 [Zero](../../../ONModel3D/StatisticalMechanics/LeeYang/Zero.lean) 的 `Admits.ne_zero`。

## 范围与核验

* 顶点、边为任意有限类型，允许空集。$p_i$ 与 $\operatorname{Im}h_i$ 任意，锥条件逐点为严格不等式。
* 证明没有用到 $N\ge2$ 和边的两端不同，两项前提按题面保留。
* 只证明式 (1) 的无零结论。带独立荷源的版本不在本题内。
* `lake build +ONModel3D.StatisticalMechanics.LeeYang.Partition:olean` 通过。`#print axioms` 只列 `propext`、`Classical.choice`、`Quot.sound`。未运行 Comparator。

# 有序长柱的横向振子谱

按[入口](../ENTRY.md#有序长柱的横向振子谱)与[输入](../input/README.md#ordered-cylinder)，题面固定在 `a3f09eb7`，参考稿为 `cf2f7114` 的 `doubling/oscillator.md` 和 `affinity.md`。解答位于 [Cylinder](../../../ONModel3D/StatisticalMechanics/Cylinder/)，使用前缀 `QFTModel.ONModel3D.StatisticalMechanics.Cylinder`。此处记录已经检查的接口。最终的 `oscillator_spectrum` 还需证明长柱极限。

## 体刚度与有限宽度

* `Bulk.exists_measured` 在给定的有序点选取同一个体刚度和响应律。用平面转动将磁化方向转入单位横向轴，其响应恰为该刚度。
* `Vacuum.vacuum` 给出每个正宽度的最大本征值 `Vacuum.lead`。紧自伴性和严格正核给出首波的单重性与全正交群不变性。`Stationary.law` 以首波平方加权，各层间的转移密度为 `Stationary.P`。
* `Degree.exists_embedding` 给出每个内部类型的最小次数无迹张量实现。`Casimir.exists_casimir` 沿题面指定的坐标平面求导，按不重复的坐标对求平方和。`Restriction.multiplicity_free` 对第一坐标轴的稳定子成立，含反射。`Fock.multiplicity_eq` 按原槽位对称条件将极化重数写成交织空间维数。

## 低能量覆盖

[Extension.coverage](../../../ONModel3D/StatisticalMechanics/Cylinder/Extension/Result.lean) 已独立证明。这里直接在转移核上实现虚角估计，避免用高次表示的逐项分类。设 $f$ 为严格正的首波，$b$ 为首值，$F$ 为能量 $E$ 的非零交织映射。把每一层同一坐标平面的转动复化，在 $L$ 次转移的每一步取半径 $1/(L\sqrt L)$。以 $f$ 加权的上确界范数下，实角部分保持 $f$，每步额外代价至多 $\exp(2\beta/L)$。另一方面实角上的作用为 $b^L e^{-LE}$ 乘以总转角的表示。Cauchy 导数估计给出

$$
\|F(D_{ij}v)\|_f\le e^{2\beta+B}\sqrt L\,\|Fv\|_f
\qquad (LE\le B).
$$

用两次后在 $\|Fv\|_f$ 取到最大值的点读 Casimir 方程，得 $c\le N^2 e^{4\beta+2B} L$。在最小无迹实现上，矩阵单位的平方和与槽位置换给出 $n^2\le N(c+n)$ 与 $c\le n(N-1)+n(n-1)$，见 `Rank.lower` 与 `Rank.upper`。前者推出覆盖，后者使有界次数范围中的平移量一致有界。

## 从热迹到计数

[Assembly.of_translation](../../../ONModel3D/StatisticalMechanics/Cylinder/Assembly/Trace.lean) 已将完整谱结论归约为保留横向平移的一致迹估计 `Assembly.Translation`。对同一宽度，`Spectral.twisted` 在半程核上写出转移谱和，`Projected.result` 做正交群特征标和动量投影，所得正是题面的副本重数。`Energy.trace` 以绝对可和的振子包络压住基本域外的动量。`Count.window` 在移位的指数坐标上取连续上下测试，逐个正整数时刻的热迹已足以推出最终的整数等式。`Singlet.cluster` 由此取出首簇，总重数十、零动量二，适用于 $N=2$。

## 保留平移的极限

`Frame.split` 将全正交群的 Haar 概率分解成首列方向与独立的稳定子标架。可测代表用首轴与目标向量差的正交补上的反射取得。`Character.bound_shift` 对任意强连续酉表示给出式 (4) 的整体估计，界中不出现随宽度增长的表示维数。

尚需把相对真空的热迹渐近和定向两层的亲和度极限接到该投影。固定半程为 $rL/2$。必须覆盖全部偶宽，保持先取宽度极限、再放大辅助长宽比的次序。

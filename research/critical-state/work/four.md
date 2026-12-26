# 四个正交平面的固定中心

按[题面](../input/README.md#four-orthogonal-planes)接续[五平面](five.md)，目标是 $N\ge8$ 在 $\beta>0$ 且 $m_*(\beta)=0$ 时的普通自由立方盒全列极限，以及在临界温度的唯一自由盒极限。题源 [22718a69](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/22718a69922430bf665ac1f8c201b8911949693b/research/phase-diagram/work/centerstep/move.md)。代码在 [FixedCenter/Four](../../../ONModel3D/StatisticalMechanics/FixedCenter/Four/)。

## 参数

对固定中心只需在对数幂大于一处取一组参数。选易平面参数 $Q=20.9>104/5$，可沿用多轮扫描版的压强界。记 $a=4/Q$，$e=5a/2-3a^2$，则 $(4a+2e)/3>0.5009$。两平面的比较目标为每点误差 $O(t^{0.5002})$。后续沿用五平面的两次 Hölder 比较常数和带罚的最优替换费用。

## 已核部分

* [Exchange](../../../ONModel3D/StatisticalMechanics/FixedCenter/Four/Exchange/Result.lean) 和 [Closure](../../../ONModel3D/StatisticalMechanics/FixedCenter/Four/Closure/Result.lean) 在两平面转移界下给出固定中心极限。三个比较共用第一平面的倾斜律。先送高度，再送底面，四平面合荷后用换尺度指数 $0.25005$，误差剩余幂次为 $0.0001$。
* [Band](../../../ONModel3D/StatisticalMechanics/FixedCenter/Four/Band/Result.lean) 从二次场幂和零和场的高斯支配推出副本乘积增压幂 $1/(1-e)$。使用质量参数非零的预解式及其平方的迹估计。
* [Scan](../../../ONModel3D/StatisticalMechanics/FixedCenter/Four/Scan/Tower.lean) 定义多轮估计的观测次序、后验检验与独立币。未作决定时，预测的一次矩可以在上一轮支付。
* [Ultra](../../../ONModel3D/StatisticalMechanics/FixedCenter/Four/Ultra/Result.lean) 对内点的反向半边配对后递归收缩，给出固定奇偶性下的定向数比较及单边计数的方差和指数矩界。[Merge](../../../ONModel3D/StatisticalMechanics/FixedCenter/Four/Merge/Result.lean) 在固定合并次数下把差写成平方和。[Net](../../../ONModel3D/StatisticalMechanics/FixedCenter/Four/Net/Result.lean) 用净流分解双向计数。
* [Round.lower](../../../ONModel3D/StatisticalMechanics/FixedCenter/Four/Round/Result.lean) 已给出小磁化段。在 `Pressure.Window` 内，若 $M\le u^{1.6}$，则 $hM\operatorname{Var}(\sum_i Y_i^2)/V\le u^{8.0001}$，对足够小的 $u$ 和随后足够大的偶周期立方体一致成立。证明用 [Scan.expense_bound](../../../ONModel3D/StatisticalMechanics/FixedCenter/Four/Scan/Result.lean) 控制自适应选择的误差，用 [Sweep.bounds](../../../ONModel3D/StatisticalMechanics/FixedCenter/Four/Sweep/Result.lean) 和二次谐波上尾支付各轮费用。
* 在大磁化段，[Rank.bound](../../../ONModel3D/StatisticalMechanics/FixedCenter/Four/Rank/Window.lean) 给出稀疏记录下的谱分解和四项平均控制。[Sign.Columns](../../../ONModel3D/StatisticalMechanics/FixedCenter/Four/Sign/Columns.lean) 给出带外投影记录时的两条列估计。
* [Wick.shell_covariance_le](../../../ONModel3D/StatisticalMechanics/FixedCenter/Four/Wick/Bound.lean) 允许各点不同的半正定二次罚。格点 Green 函数与块 Green 函数使用[同一列指标的分解](../../../ONModel3D/StatisticalMechanics/FixedCenter/Four/Green/Factor.lean)。比较路径的每个步骤仅用标量协方差。[Pair](../../../ONModel3D/StatisticalMechanics/FixedCenter/Four/Pair/Result.lean) 将一、二、三、四枚测试腿化为开放路径，可重复使用同一位置。
* [Trace](../../../ONModel3D/StatisticalMechanics/FixedCenter/Four/Trace/Table.lean) 给出单边指数矩比较。[Strand](../../../ONModel3D/StatisticalMechanics/FixedCenter/Four/Strand/Result.lean) 完成给定角向图的局部比较，[Leaf](../../../ONModel3D/StatisticalMechanics/FixedCenter/Four/Leaf/Result.lean) 给出固定方向数据的耗散界。[Harmonic.bound](../../../ONModel3D/StatisticalMechanics/FixedCenter/Four/Harmonic/Result.lean) 在易平面压强界下得到棱柱的一次与二次谐波矩估计。

## 易平面压强界

[Pressure.bound](../../../ONModel3D/StatisticalMechanics/FixedCenter/Four/Pressure/Result.lean) 在 $N\ge8$、$\beta>0$、$m_*(\beta)=0$ 下给出所用的压强界，已可直接供给 `Harmonic.bound`。大磁化段取 $u^{1.6}\le M\le 2u$。在 [Wick.test_le](../../../ONModel3D/StatisticalMechanics/FixedCenter/Four/Wick/Result.lean) 中，同时改变实高斯记录和补偿场，对有限维积分做两次微分，以散度的平方控制二阶项。额外记录的代价使用 $y^2/(B+ty)$ 的凸性和斜率界。先在全部位置加噪，合并随机抽样的尾项，再投影到已记录的位置。[Charge.input](../../../ONModel3D/StatisticalMechanics/FixedCenter/Four/Charge/Result.lean) 给出该比较的图上一致常数，[Range.upper_of_comparison](../../../ONModel3D/StatisticalMechanics/FixedCenter/Four/Range/Comparison.lean) 将它接到谱估计。

## 有限读数

固定有限图和 $b$，先用 $m$ 个方差 $\Delta=b/m$ 的独立复高斯增量。沿枝每个相邻角差的耦合为 $T_{j-1}T_j/\Delta$，其中 $T_0=1$。保留末端箭头后，每段给出同一净流的 Bessel 函数比。[Chain](../../../ONModel3D/StatisticalMechanics/FixedCenter/Four/Chain/Result.lean) 给出这张有限图的正展开。[Endpoint](../../../ONModel3D/StatisticalMechanics/FixedCenter/Four/Endpoint/Result.lean) 积掉每个未读增量，[Lifted.transfer_id](../../../ONModel3D/StatisticalMechanics/FixedCenter/Four/Lifted/Result.lean) 对未截断的单时刻对数增压给出可积性及投影等式。[Tilted](../../../ONModel3D/StatisticalMechanics/FixedCenter/Four/Tilted/Mass.lean) 把整条网格和每个单时刻的质量都还原为原图角配分比。

至 `d03ae141` 的 949 个四平面模块已经逐件严格检查。5,360 个公开声明通过签名与公理检查，依赖的公理限于 `propext`、`Classical.choice`、`Quot.sound`。

## 在途

还需把逐边尾界和标记重采接到有限读数，合并角向预测、耗散、转动及小半径估计，最后给出两平面转移界。$N=8,9$ 的最终声明尚未交付。

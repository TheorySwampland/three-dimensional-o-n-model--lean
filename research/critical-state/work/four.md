# 四个正交平面的固定中心

按[题面](../input/README.md#four-orthogonal-planes)接续[五平面](five.md)，目标是 $N\ge8$ 在 $\beta>0$ 且 $m_*(\beta)=0$ 时的普通自由立方盒全列极限，以及在临界温度的唯一自由盒极限。题源 [22718a69](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/22718a69922430bf665ac1f8c201b8911949693b/research/phase-diagram/work/centerstep/move.md)。代码在 [FixedCenter/Four](../../../ONModel3D/StatisticalMechanics/FixedCenter/Four/)。

## 参数

对固定中心只需在对数幂大于一处取一组参数。选易平面参数 $Q=20.9>104/5$，可沿用多轮扫描版的压强界。记 $a=4/Q$，$e=5a/2-3a^2$，则 $(4a+2e)/3>0.5009$。两平面的比较目标为每点误差 $O(t^{0.5002})$。后续沿用五平面的两次 Hölder 比较常数和带罚的最优替换费用。

## 已核部分

* [Exchange](../../../ONModel3D/StatisticalMechanics/FixedCenter/Four/Exchange/Result.lean) 和 [Closure](../../../ONModel3D/StatisticalMechanics/FixedCenter/Four/Closure/Result.lean) 在两平面转移界下给出固定中心极限。三个比较共用第一平面的倾斜律。先送高度，再送底面，四平面合荷后用换尺度指数 $0.25005$，误差剩余幂次为 $0.0001$。
* [Band](../../../ONModel3D/StatisticalMechanics/FixedCenter/Four/Band/Result.lean) 从二次场幂和零和场的高斯支配推出副本乘积增压幂 $1/(1-e)$。使用质量参数非零的预解式及其平方的迹估计。
* [Scan](../../../ONModel3D/StatisticalMechanics/FixedCenter/Four/Scan/Tower.lean) 定义多轮估计的观测次序、后验检验与独立币。未作决定时，预测的一次矩可以在上一轮支付。
* [Ultra](../../../ONModel3D/StatisticalMechanics/FixedCenter/Four/Ultra/Result.lean) 对内点的反向半边配对后递归收缩，给出固定奇偶性下的定向数比较及单边计数的方差和指数矩界。[Merge](../../../ONModel3D/StatisticalMechanics/FixedCenter/Four/Merge/Result.lean) 在固定合并次数下把差写成平方和。[Net](../../../ONModel3D/StatisticalMechanics/FixedCenter/Four/Net/Result.lean) 用净流分解双向计数。

## 在途

仍需完成易平面压强、带高斯枝的局部相位预测与斜率估计，并把这些估计接入两平面转移。此阶段尚未给出 $N=8,9$ 的最终声明。

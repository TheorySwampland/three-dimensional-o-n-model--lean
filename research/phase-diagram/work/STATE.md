# 相图与红外极限的证明进度

[两条主命题](../input/README.md)均待证。已核模块通过原生 Lean 增量构建，所列定理只用 `propext`、`Classical.choice`、`Quot.sound`。

## 相图

* [Magnetization](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/Magnetization.lean) 从[临界态的平移平均](../../../ONModel3D/StatisticalMechanics/Averaging.lean)和 Gibbs 闭图出发，对任意正整数 $N$ 和实 $β$ 证明最大值取到、$0\le m_*\le1$、$m_*$ 上半连续及在所有零点连续。正磁化等价于存在磁化非零的平移不变 Gibbs 态，故临界逆温度非负，严格下侧的正逆温度上 $m_*=0$。
* 相图的输入是每个正逆温度的平移不变 Gibbs 态。纯相分类和自发磁化连续性已有研究稿。还需独立排除 $\beta>\beta_c$ 时再次出现零磁化。

## 红外极限

* 红外极限取任意有磁化的平移遍历态。参考稿在 $N=2,3,4$ 得到完整的横向极限。$N\ge5$ 时已知的严格纵横振幅比较仍不足以排除纵向模式。$N=1$ 时目标为这个尺度上的零场。

## 接续

本单元负责形式化自有论证、标准引理和原生核验。未解数学输入按精确条件交研究端，收到本机自有稿件版本、路径及适用范围后再接入。

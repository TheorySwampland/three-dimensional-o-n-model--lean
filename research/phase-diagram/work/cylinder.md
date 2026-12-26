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

[Assembly.window](../../../ONModel3D/StatisticalMechanics/Cylinder/Assembly/Window.lean) 已将题面连同体刚度归约为 `Temperature` 与 `Oriented`，两者均只读有限周期实自旋。这里先固定长宽比，宽度取全体趋于无穷的偶数。

* `Affinity` 用第一层均值方向分解正交群作用。`Smoothing` 在稳定子上取正多项式核，使所需的检验落到固定维数。`Chart` 和 `Zoom` 按坐标平面逐个转动，`Rotor` 用高斯分部积分及换序误差恢复 Casimir 的指数因子。这些界可同时用于题面中所有随宽度增长的内部类型。
* `Mixture.integral_read` 把两段半程 $rL/2$、$RL/2$ 的归一化核乘积还原为时间长度 $ML$ 的周期分布，要求 $r+R=2M$。总质量恰为 $\Theta_M/\sqrt{\Theta_r\Theta_R}$。从两层同时读取零模方向差及每对非零相反动量的两种实分量。`Characteristic.model` 在同一空间计算极限高斯律的特征函数，零模方差为 $rR/(2\rho(r+R))$。
* `Hellinger.transfer` 用截断密度比把有限读数的弱极限转成亲和度估计。设 $q$ 是所保留的质量因子，$K$ 是密度比所需的矩界，$D$ 是截点，$\eta$ 是较长半程的亲和度亏损。误差至多为
  $$
       \epsilon+8\left(\sqrt{1-q}+\frac{\sqrt K}{D}+D^2\eta\right).
  $$
  `Truncation.local_input` 先定足够大的同奇偶 $R$，再定足够多的频率，最后让所有偶宽趋于无穷。$K$ 对 $R$ 只有多项式增长，$\eta$ 指数下降。
* `Gauge.Tilted.finiteLaw` 先对两层作共同转动，把首层平均自旋调到北极。首层均值为零的集合在零场下为零测集。此处的可测代表在北极连续，横向稳定子平均与任意选取代表给出同一结果。在正场下可由对称性略去稳定子平均。`Bias.remove` 只需两端模长平方误差乘总场趋于零。

## 有限周期输入

`Typical.exponential` 已给零场立方柱的固定精度指数集中。`Increment.bound` 由体响应给出 $j=\lfloor\sqrt L\rfloor$ 时层均值增量的锐上界，所需的频率尾由 `Band.of_limits` 归到立方压强误差与热迹多项式界。前者用 `Excess.input` 的三向加倍比较，后者用 `Shape.Relative.theta_le`。

尚待闭合的两项输入如下。

* `Temperature` 对每个固定正整数长宽比，在 $t=L^{-\delta}$ 到 $2L^\delta$ 上需要有场纵向曲率的余项、下端及零场的径向误差、上端和两倍处的相对压强收敛，以及立方体在 $t=L^\delta/4,L^\delta/2$ 的加倍压差。实际场强为 $\rho t/(m L^2)$。
* `Oriented` 在同一类下端需要选向后两层有限频率的联合高斯极限，首层方向由该层自旋给出。

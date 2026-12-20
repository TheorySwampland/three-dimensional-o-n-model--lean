# 相图与红外极限的证明进度

[两条主命题](../input/README.md)均待证。[原声明、四题覆盖与剩余输入](COVERAGE.md)分开登记。已核模块通过原生 Lean 增量构建，所列定理只用 `propext`、`Classical.choice`、`Quot.sound`。

## 相图

* [Magnetization](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/Magnetization.lean) 从[临界态的平移平均](../../../ONModel3D/StatisticalMechanics/Averaging.lean)和 Gibbs 闭图出发，对任意正整数 $N$ 和实 $β$ 证明最大值取到、$0\le m_*\le1$、$m_*$ 上半连续及在所有零点连续。正磁化等价于存在磁化非零的平移不变 Gibbs 态，故临界逆温度非负，严格下侧的正逆温度上 $m_*=0$。
* [OneComponent](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/OneComponent.lean) 用已有布尔模型的有限图耦合比较和低温有序性证明 $N=1$ 时正边界磁化对非负逆温度不减，正磁化区非空且恰好为 $(β_c,\infty)$。临界点严格为正，自发磁化在那里为零且连续。其余有序温度的连续性和相分类仍待证。
* [Mixture](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/Mixture.lean) 的 `phase_realization` 证明任一事件概率可测的平移不变 Gibbs 相族，按指定概率分布混合得到唯一的平移不变 Gibbs 态。`classify_of_decomposition` 将题面中的实现性与分解的逆向从其余条件推出。指定态的混合分布唯一性见下。
* [Exterior](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/Exterior.lean) 将平移不变可积函数在 $L^1$ 中用指定区域外的连续柱测试逼近。`integral_residual_invariant` 允许在 DLR 中插入任何这样的权重。[Conditioning](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/Conditioning.lean) 证明按几乎处处平移不变的正概率事件条件化仍得平移不变 Gibbs 态。`ergodic_of_stationary_extreme` 与 `ergodic_of_pure` 给出平移不变 Gibbs 态的极端性到遍历性的推论。全体 Gibbs 中的极端性逆向另需研究稿中的尾平凡性。
* [Extreme](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/Extreme.lean) 用所有连续测试的积分嵌入实直积，在紧的最大化集合上取极端点。`exists_ergodic_max` 证明每个连续测试都能在遍历 Gibbs 态上达到平移不变最大值。`exists_ergodic_of_max` 保留指定的最大磁化向量，`exists_ergodic_maximizer` 对任意维数和实逆温度保证遍历最大化态存在。
* [Orthogonal](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/Orthogonal.lean) 从归一化球面积的原定义证明正交变换保持参考测度、Gibbs 性和平移不变性，磁化随之转动。`exists_ergodic_with_mean` 对任意磁化球面点给出恰有该均值的遍历 Gibbs 态。`rotate_free_limit` 证明每个自由局部子列极限都有全部内部正交对称性，不预设空间平移不变。`magnetization_free` 证明全列自由极限磁化为零。
* [ZeroRadius](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/ZeroRadius.lean) 在平移不变 Gibbs 态唯一且该态纯时证明零半径相图的全部分类条款。`classify_of_unique` 只需全体 Gibbs 态至多一个，`classify_zero` 对任意 $N$ 无条件覆盖 $β=0$。
* [Comparison](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/Comparison.lean) 将单分量的有限体积边界比较推广到任意非负逆温度和任意两组有序边界。正边界聚点同时支配所有 Gibbs 态的递增柱测试。[Maximal](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/Maximal.lean) 的 `maximal_unique` 由全部单点均值取上界得到唯一性。`unique_gibbs_one_of_le` 和 `classify_one_of_le` 在 $N=1$、$0\le β\le β_c$ 证明全体 Gibbs 态唯一以及完整的 `ClassifiesPhases`。
* [Endpoint](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/Endpoint.lean) 的 `unique_stationary_at_endpoint`、`pure_of_maximal_one` 与 `ergodic_of_maximal_one` 在任意非负逆温度证明单分量每个端点的平移不变 Gibbs 态唯一、在全体 Gibbs 态中极端且平移遍历。尚需排除有序温区中磁化长度偏小的遍历 Gibbs 态。
* [EndpointClassification](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/EndpointClassification.lean) 的 `classification_one_iff` 将单分量的全部分类条款等价为遍历态均达最大磁化长度。`phase_diagram_one_iff` 进一步将原声明的单分量特例等价为有序温区 $β>β_c$ 上遍历态均达最大长度及正逆温度上遍历态图闭。
* [Mean](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/Mean.lean) 在 $L^2$ 中取满足各平移不变态均值约束的有界连续测试集合的闭包，投影得到单个平移不变向量观测量。[Identification](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/Identification.lean) 的 `map_invariant_mean` 在任意可测遍历相族的混合下证明该观测量的律正是磁化参数分布，因而 `mixingLaw_unique` 给出同一自旋律的混合分布唯一性。
* [Barycenter](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/Barycenter.lean) 的 `phaseMixture_exists` 从相族的弱连续性和覆盖遍历态推出每个平移不变 Gibbs 态的混合表示。证明将 Krein–Milman 定理用于期望坐标，利用混合像的紧性和凸性。`classify_of_continuous_family` 将事件可测、混合分布存在唯一性及实现性完整接入题面。
* [Classification](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/Classification.lean) 的 `classification_iff` 将题面的完整分类等价为三项逐遍历态结论，即磁化长度皆为最大值、给定磁化向量的遍历态唯一、遍历态在全体 Gibbs 态中极端。固定最大向量的平移不变态构成暴露面，从而遍历唯一性推出该面仅有一个态，闭图给出相族的弱连续性。
* [Temperature](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/Temperature.lean) 的 `phase_diagram_iff` 保留相图完整量词，将温度部分归约到小逆温度区间零磁化、至少一个正磁化点、正磁化集向上封闭、正逆温度上的遍历 Gibbs 态图闭。已证分类时，图闭与自发磁化连续等价。`ordered_interval` 不要求磁化值本身单调。
* [Mixing](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/Mixing.lean) 的 `ergodic_of_smallCovariance` 只需每对连续柱测试的协方差在某个位移上任意小。[Correlation](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/Correlation.lean) 直接使用通用格点库 `e4b2ad52` 的 `maximal_correlation_bound_explicit`，以常数 $300$ 在取态的极限前一致选定位移。若所有遍历态满足原库的 `IsReflectionPositiveState`，则正逆温度上的遍历图闭；若它们还都达到最大磁化长度，则自发磁化连续。原库前提含平移混合、空间立方对称以及坐标和面对角反射正性。
* [Tilt](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/Tilt.lean) 与 [Pure](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/Pure.lean) 的 `tendsto_exterior_covariance` 用一对相反的有界密度扰动和极端性，证明固定连续测试与一致有界、支集逃向无穷的任意连续柱测试的协方差趋零，不要求纯态平移不变。
* [StrongMixing](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/StrongMixing.lean) 的 `tendsto_covariance_of_pure` 把上述结论延拓至平移不变纯 Gibbs 态上的任意两个平方可积函数，给出沿余有限滤子的平移混合。`reflectionPositive_of_pure` 因而只需另外提供空间立方对称、坐标及面对角反射正性。
* [PureMixture](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/PureMixture.lean) 的 `eq_of_pure_mixture` 将纯 Gibbs 混合律识别为满支撑混合分布下连续族的每个成员。[Haar](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/Haar.lean) 构造内部实正交群的归一 Haar 概率以及连续测试的群平均。`eq_of_pure_average` 对任何 Gibbs 态证明，若它的正交平均是纯态，则原态等于该平均，不需要原态满足平移或转动不变。
* [Influence](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/Influence.lean)、[Oscillation](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/Oscillation.lean) 与 [Dobrushin](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/Dobrushin.lean) 按自有稿 `5b5c1ac` 的 `work/ising-ii/annulus/temperature.md` 中逐点影响估计，对原格作单点更新。在 $|β|\le 1/1000$ 时每次更新消去被更新点的原振幅，给邻域每点的新增上界至多为该振幅的 $1/32$。对原支撑逐点更新一轮，总上界至少减半。`unique_gibbs_high_temperature` 对所有 $N$ 证明此区间内全体 Gibbs 态唯一。
* [HighTemperature](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/HighTemperature.lean) 的 `classify_high_temperature`、`zero_high_temperature`、`continuousAt_high_temperature` 和 `exists_unique_free_high_temperature` 给出同区间的全部分类条款、零磁化、连续性和全列自由极限存在唯一。`criticalBeta_pos_iff_ordered` 将临界点严格正性等价为有序点存在，有序点一旦存在即得 $β_c\ge 1/1000$。`phase_diagram_iff_above` 只需在此区间以上证明有序点存在、连续性、正磁化向上封闭及全部分类。
* [TwoPoint](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/TwoPoint.lean) 的 `spinTwoPoint ν x` 取原点和 $x$ 的自旋点积期望，不除以 $N$。任意自旋律下对律弱连续、绝对值至多一、对角为一。在平移不变时是偶函数，`integral_norm_sq_spin_sum` 给出任意有限支撑实系数向量自旋和的二阶矩公式。
* [MeanBound](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/MeanBound.lean) 的 `realizes_invariant_mean` 证明每个平移不变平均自旋的支撑值都被某个平移不变 Gibbs 态实现。`sq_spontaneousMagnetization_ge_of_tendsto` 从各连续平均测试的二阶矩下界导出题面最大磁化平方下界。[Period](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/Period.lean) 以有限周期构形的均匀平移轨道和 Jensen 不等式证明 `integral_torusMean_le_test`，将全周期平均自旋平方的下界传给每个这样的测试，无需事先假定相分类。
* 相图的输入是每个正逆温度的平移不变 Gibbs 态。纯相分类和自发磁化连续性已有研究稿。还需独立排除 $\beta>\beta_c$ 时再次出现零磁化。

## 红外极限

* [Projection](../../../ONModel3D/QuantumFieldTheory/SpinField/OrderedPhase/Projection.lean) 的 `transverseKernel_eq` 把原核写成两个投影测试的内积除以原分母。`longitudinal_ae_zero` 与 `eval_transverseTest_ae` 证明对已满足横向自由场条件的律，每个纵向测试几乎处处为零、每个测试与其横向投影读数几乎处处相等。$N=1$ 的核恒为零。
* [Scalar](../../../ONModel3D/QuantumFieldTheory/SpinField/OrderedPhase/Scalar.lean) 的 `transverseFreeField_one_iff` 和 `transverseFreeField_zeroLaw` 识别单分量目标中的退化高斯律。`hasFieldLimit_zeroLaw_iff` 将零场极限分解为强对偶上的弱收敛、每个尺度的可积性和所有正阶混合矩消失。`goldstone_one_of_zero_limit` 在已得此收敛时取 $α=1/β$，由 $m\le1$ 补齐振幅界。研究稿 `e5f4a3f` 的 `work/continuity/scalar.md` 使用的单分量分类和有序纯相截断协方差指数衰减仍需 Lean 证明。
* 红外极限取任意有磁化的平移遍历态。参考稿在 $N=2,3,4$ 得到完整的横向极限。$N\ge5$ 时已知的严格纵横振幅比较仍不足以排除纵向模式。$N=1$ 时目标为这个尺度上的零场。
* [Sampling](../../../ONModel3D/QuantumFieldTheory/SpinField/OrderedPhase/Sampling.lean) 和 [Fluctuation](../../../ONModel3D/QuantumFieldTheory/SpinField/OrderedPhase/Fluctuation.lean) 以缩放格点上的四次幂衰减及一个连续 Schwartz 半范数控制所有构形。`tendstoUniformly_atom` 证明在强对偶中对构形一致收敛。`exists_unique_fluctuation` 对每个 $N$、每个中心向量和每个正实尺度构造唯一的题面映射，且该映射连续。`integrable_fluctuation_product` 与 `mixedMoment_fluctuation` 对任意自旋律证明每个有限尺度混合矩存在并给出计算公式。
* [Centering](../../../ONModel3D/QuantumFieldTheory/SpinField/OrderedPhase/Centering.lean) 的 `integral_fluctuation_zero` 证明对平移不变自旋律以其磁化为中心时，每尺度一阶矩严格为零。`integral_limit_zero` 将此结论传至任一题面意义的场极限。`zero_limit_of_higher_moments` 将零场目标的剩余条件缩成弱收敛和二阶以上混合矩消失。

## 接续

本单元负责形式化自有论证、标准引理和原生核验。未解数学输入按精确条件交研究端，收到本机自有稿件版本、路径及适用范围后再接入。

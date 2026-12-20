# 证明进度

[两条目标](../input/README.md)在 $N=1$ 已证明，第一题另在 $N=2,3,4$ 已证明，对任意正整数 $N$ 的完整证明均待完成。以下模块用仓根的 Lake 环境原生严编，所列已核定理的公理仅为 `propext`、`Classical.choice`、`Quot.sound`。

## 任意正整数维数

* [Cylinder](../../../ONModel3D/StatisticalMechanics/Cylinder.lean) 的 `ext_of_observe` 用有限维投影的积分唯一性确定全律。`tendsto_iff_observe` 由紧性推出所有连续柱测试的收敛等价于全律弱收敛，允许任意滤子。`eventually_subset_box` 保证每个固定窗口最终位于盒内。`free_unique` 在任意实逆温度证明自由全列极限至多一个，因而 `CriticalState N` 是次单集。尚需证明存在性。
* [FiniteVolume](../../../ONModel3D/StatisticalMechanics/FiniteVolume.lean) 的 `integral_patternLaw` 和 `integral_volumeLaw` 将题面中的积分商实现为概率律。边界向量可任意选取，盒外延拓自旋独立指定。`isFreeBoundaryState_iff_tendsto` 将全列自由极限等价为任意延拓下的弱收敛。
* [Resampling](../../../ONModel3D/StatisticalMechanics/Resampling.lean) 的 `continuous_resample_joint` 证明重采样对逆温度及构形联合连续，`integral_centered` 证明固定外部后居中的被积函数积分为零。`isCompact_gibbs` 在任意实逆温度证明 Gibbs 态集合紧，尚不含非空性。
* [FiniteDLR](../../../ONModel3D/StatisticalMechanics/FiniteDLR.lean) 的 `integral_resample_of_boundary` 对任意连续全构形测试证明有限体积重采样恒等式。用不交有限集上的乘积测度拆分积分，分离所有未接触重采样区域的键。`integral_resample_of_interior` 允许任意外部向量和独立延拓，条件是重采样区域及其邻点都位于大区域内。`integral_resample_of_subset` 对真实自旋边界允许重采样区域接触大区域的边缘。
* [GibbsLimit](../../../ONModel3D/StatisticalMechanics/GibbsLimit.lean) 的 `isClosed_gibbs_graph` 证明逆温度与 Gibbs 态的图闭。`gibbs_of_volume_cluster` 和 `gibbs_of_local_limit` 覆盖任意耗尽、任意外部向量及延拓和趋于给定值的逆温度。`free_isGibbs`、`exists_gibbs_subseq` 与 `exists_gibbs` 分别证明全列自由极限满足 DLR、任意耗尽序列有 Gibbs 收敛子列、每个逆温度存在 Gibbs 态。`exists_critical_gibbs_subseq` 在原题临界点给出对所有连续柱测试同时成立的自由盒收敛子列。
* [Translation](../../../ONModel3D/StatisticalMechanics/Translation.lean) 的 `resample_shift` 和 `gibbs_translate` 用重标号证明重采样与 Gibbs 态的平移协变。`isClosed_translationInvariant` 证明平移不变性在弱极限下保留。
* [Reduction](../../../ONModel3D/StatisticalMechanics/Reduction.lean) 的 `exists_unique_free_iff_cauchy` 和 `exists_unique_free_iff_cluster` 把第一题分别等价为各固定柱读数的 Cauchy 性和自由盒聚点至多一个。`critical_gibbs_state_iff` 把第二题等价为全体临界 Gibbs 态两两相等。`gibbs_unique_iff_observe` 只需逐柱测试比较。`exists_unique_critical_free_state_of_gibbs_unique` 由同一条件推出第一题。`tendsto_volume_of_unique` 还给出任意耗尽、任意边界和收敛温度下的全列收敛。
* [Averaging](../../../ONModel3D/StatisticalMechanics/Averaging.lean) 的 `exists_translationInvariant_gibbs` 对任意实逆温度给出平移不变 Gibbs 态。沿单个平移作平均后利用紧性同时施加所有平移。`exists_translationInvariant_gibbs_of_lower_bound` 保留一个连续测试在所有平移下的共同下界。
* [Window](../../../ONModel3D/StatisticalMechanics/Window.lean) 的 `marginal_eq_withDensity` 与 `marginal_equivalent_reference` 由窗口自身的重采样等式得到边缘律相对于独立球面测度的严格正连续密度。密度在逆温度和构形律的弱拓扑下按一致范数连续。`eventually_forall_volume_window` 对任意耗尽、边界、延拓及收敛逆温度，将弱收敛升级为各固定窗口内的全变差收敛，允许在一致有界的 Borel 测试族上同时取极限。
* [Specification](../../../ONModel3D/StatisticalMechanics/Specification.lean) 的 `gibbs_iff_specification` 将题面 DLR 等价为各有限体积概率核作用后全律不变。`integral_update_of_gibbs` 对任意可积的全构形测试成立。`norm_sub_le_of_update` 用确定外界读数的振幅控制任意两 Gibbs 态的期望差。
* [Boundary](../../../ONModel3D/StatisticalMechanics/Boundary.lean) 的 `common_mean_iff_oscillation` 对每个固定有界 Borel 柱测试证明所有 Gibbs 期望相等恰好等价于逐盒对所有确定边界的振幅趋零。`critical_iff_boundary_oscillation` 无附加条件地等价改写第二题。`uniform_window_of_unique` 在唯一时允许任意边界向量、延拓和窗口内单位有界测试同时变化。`gibbs_unique_iff_oscillation` 及 `free_iff_windowMean` 允许改用能在 Gibbs 态中识别一个给定律的有界 Borel 测试族，分别对应任意边界和固定原点自由立方盒，所需识别性是显式前提。
* [Axis](../../../ONModel3D/StatisticalMechanics/Axis.lean) 的 `axisMoment` 是固定轴平方的联合幂，可在每个点乘同一个 Borel 纬带指示函数，取全集时恰为原联合矩。`gibbs_unique_iff_axis` 和 `free_iff_axis` 对固定站点集（可取 `slab k a m`）保留任意支撑、任意次数逐项取极限。[Approximation](../../../ONModel3D/StatisticalMechanics/Approximation.lean) 的 `AxisMomentsAgree.integral_eq` 从联合矩相等及一次条件平均后的一致多项式逼近推出该读数期望相同。参见自有研究稿 `96786be` 的 `work/continuity/cap.md` 式 (3) 和末节。其中逼近存在性尚未证明。
* [DotKernel](../../../ONModel3D/StatisticalMechanics/DotKernel.lean) 的 `DotKernel.eq_zero_of_exp` 以指数展开、各阶非负二次型和 Stone–Weierstrass 定理证明紧空间分点坐标的指数点积核确定所有连续线性泛函。[BondTransform](../../../ONModel3D/StatisticalMechanics/BondTransform.lean) 的 `denseRange_bondTransform` 用 Hahn–Banach 分离及球面测度满支撑，对任意 $N$、$β>0$ 证明单根键积分算子在连续函数的一致范数下像稠密，对应自有稿 `work/ising-ii/prism/layer.md` 的逐层恢复步骤。
* [Region](../../../ONModel3D/StatisticalMechanics/Region.lean)、[SingleSite](../../../ONModel3D/StatisticalMechanics/SingleSite.lean) 与 [Recovery](../../../ONModel3D/StatisticalMechanics/Recovery.lean) 用单点 DLR 从区域边缘律恢复外邻点。先用剩余键权的倒数构造旧区域测试，抵消其余键，再以单键稠密性恢复按配分函数倒数加权的联合测度，最后恢复被更新点。[Layer](../../../ONModel3D/StatisticalMechanics/Layer.lean) 的 `eq_of_two_layers` 对任意正整数 $N$、$β>0$ 证明任意两 Gibbs 态若在一对相邻坐标层同律则相等，毋需平移或内部对称。
* [Slab](../../../ONModel3D/StatisticalMechanics/Slab.lean) 的 `eq_of_slab_moments` 用两层恢复和[纯态的正交平均](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/Haar.lean)，给出单轴矩判据的识别前提。输入为正逆温度、内部不变的纯参考态及对两层内部不变读数的 `SlabApproximation`。此处只需全正交群平均，原稿式 (3) 涉及的保持无向轴的子群也保持这些测试。仍需构造有限片逼近和证明所需联合矩相等或收敛。

## 单分量

[模型定义](../../../ONModel3D/Definition/Ising.lean) 已有球面与两个符号的等价、各符号的质量及内积公式。

* [Sign](../../../ONModel3D/StatisticalMechanics/Ising/Sign.lean) 的 `lawEquiv` 建立全构形概率律的双射。`mass_pattern` 与 `finiteExpectation_one` 将任意有限域上的积分商化为布尔构形的加权和之商。
* [Gibbs](../../../ONModel3D/StatisticalMechanics/Ising/Gibbs.lean) 的 `resample_eq_gibbsAverage`、`gibbs_iff` 与 `translationInvariant_iff_boolean` 在任意逆温度识别原布尔模型的重采样、双向 DLR 和平移不变条件，包括允许依赖外部的任意局部测试。
* [Box](../../../ONModel3D/StatisticalMechanics/Ising/Box.lean) 用 `mem_plusBoxBonds` 和 `boxExteriorWeight_eq_bonds` 逐键核对正、自由和任意向量边界。`abs_integral_siteProbe_le_plus` 用原有 `abs_boxExteriorExpectation_spin_le_plus` 支配任意单分量 Gibbs 态的单点均值，未假定平移不变。`tendsto_plusLaw_origin` 使用正边界磁化的全列极限。
* [Critical](../../../ONModel3D/StatisticalMechanics/Ising/Critical.lean) 的 `spontaneousMagnetization_eq_plus` 证明每个非负逆温度的平移不变最大磁化等于正边界极限。正边界聚点逐点支配所有 Gibbs 态，再用其平移给出各点共同下界，平移平均保留下界。`criticalBeta_one` 由此识别两种定义的临界点，使用原有临界点正性排除 $β=0$。经 `gibbs_iff` 与 `IsingI.Gibbs.unique` 得 `critical_gibbs_unique`，继而得到两题的精确单分量特例 `exists_unique_critical_free_state_one` 和 `exists_unique_critical_gibbs_state_one`。两项均以原题代入 $N=1$ 的完整类型核过，来源为 `ONModel3D.StatisticalMechanics.Ising.Critical`，仅依赖三标准公理。固定的 Ising 证明为 `556d506`，布尔定义为 `ef23ff3`。
* [Free](../../../ONModel3D/StatisticalMechanics/Ising/Free.lean) 的 `encode_freeBoxLaw` 用固定负号延拓识别原有限盒概率律。`free_iff_boolean` 在任意实逆温度证明两种自由边界态定义双向等价。`exists_unique_free_one` 直接传递布尔模型的 `exists_freeBoundaryState_of_nonneg`，在整个非负逆温度区间证明第一题的单分量版本。

## 两分量

* [FreeVolume](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/XY/FreeVolume.lean) 将小区域自由边界能量放到任意包含它的大区域，只保留两端都在小区域内的键。以积测度的投影一致性保持配分函数和观测分子，用 `readings_free_le` 比较任意有限字符在不同体积和耦合下的期望。参考自有稿 `5b5c1ac` 的 `work/infrared/scale.md` 第 36–44 行。
* [Free](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/XY/Free.lean) 的 `XY.free_cluster_eq` 证明任意两种穷尽的自由聚点相同，`XY.tendsto_freeLaw` 得所有非负逆温度的全列极限。由 `XY.unique_free` 和原定义阈值非负性得到第一题 $N=2$ 的完整特例 `XY.exists_unique_critical_free_state_two`。已核对题面类型、声明来源和三标准公理。这里不用平移不变 Gibbs 态分类及任意 Gibbs 态唯一性。
* [FreeTranslation](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/XY/FreeTranslation.lean) 的 `XY.criticalState_spec` 给出两分量临界自由态的平移不变性、DLR 与内部正交不变性。[PlanarDiagram](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/PlanarDiagram.lean) 的 `XY.criticalState_pure` 证明该态在全体 Gibbs 态中极端，`XY.critical_stationary_unique` 证明每个平移不变的临界 Gibbs 态都等于它。`XY.stationary_eq_free_of_le` 覆盖整个 $0<β≤β_c(2)$。
* 临界点处任意 Gibbs 态的唯一性仍待证。由 `zero_two_of_le` 与 `XY.isotropic_plus_of_zero` 已知临界对齐态内部正交不变，故 [BondAverage](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/XY/BondAverage.lean) 的 `XY.gibbs_unique_iff_bonds` 适用。所缺的是对没有平移不变假设的每个 Gibbs 态逐键验证点积期望相等。

## 最大磁化与临界分类

[ZeroMagnetization](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/ZeroMagnetization.lean) 的 `stationary_unique_iff_zero` 和 `stationary_pure_of_zero` 适用于所有有限 $N$、$β>0$。[MaximalPhase](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/MaximalPhase.lean) 证明即使 $m_*>0$，最大长度的每个向量也各自确定唯一平移不变 Gibbs 态，且其在全体 Gibbs 态中纯。临界平移不变分类与 $m_*(β_c)=0$ 等价。[ContinuousDiagram](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/ContinuousDiagram.lean) 的 `zero_at_critical_of_two_le`、`stationary_eq_of_le_critical_of_two_le` 和 `critical_pure_of_two_le` 覆盖全部 $N\ge2$。其中三分量使用 [Three/Classification](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/Three/Classification.lean)。同一入口的 `tendsto_periodic_of_two_le` 给出局部最终单射的有限周期商在逆温度同时趋于任一正值时的全列极限。对 $N\le4$，普通自由盒的固定中心比较已完成。对 $N\ge2$ 还须处理没有平移不变性的临界 Gibbs 态。

## 固定中心的自由盒

* 自有稿 `27b535f` 的 `work/center-plane/twoblock.md` 用两组一维或二维方向。[Word](../../../ONModel3D/StatisticalMechanics/FixedCenter/Word.lean) 和 [Test](../../../ONModel3D/StatisticalMechanics/FixedCenter/Test.lean) 把两个角向单项式的实部 $F,H$ 组成 $F-H\pm FH$。[Response](../../../ONModel3D/StatisticalMechanics/FixedCenter/Response.lean) 先积分第二块方向，再对第一块用正关联。[Comparison](../../../ONModel3D/StatisticalMechanics/FixedCenter/Comparison.lean) 证明沿第一块实轴提高任意一组非负外场时，两个均值都不减。交换两块及符号即得反向不等式。
* [Pin](../../../ONModel3D/StatisticalMechanics/FixedCenter/Pin.lean) 将小盒外的有限个自旋固定在同一方向。[Monotone](../../../ONModel3D/StatisticalMechanics/FixedCenter/Monotone.lean) 证明正边界单点磁化随区域扩大不增。[BoundaryLimit](../../../ONModel3D/StatisticalMechanics/FixedCenter/BoundaryLimit.lean) 用平移平均控制共同极限，再用单次反射证明自发磁化为零时每个正边界聚点都内部正交不变。空间平均只用于估计单点均值。
* [Squeeze](../../../ONModel3D/StatisticalMechanics/FixedCenter/Squeeze.lean) 和 [Limit](../../../ONModel3D/StatisticalMechanics/FixedCenter/Limit.lean) 对任一自由盒聚点的任一固定平移，先固定内盒送外半径趋于无穷，再沿正边界的同一子列扩大内盒。上下界相等。[Equality](../../../ONModel3D/StatisticalMechanics/FixedCenter/Equality.lean) 将两测试相减，经两次反射和复多项式稠密性识别整格概率律。由此取得自由聚点的平移不变性。
* [Result](../../../ONModel3D/StatisticalMechanics/FixedCenter/Result.lean) 的 `exists_unique_critical_free_state_of_le_four` 是第一题加 $N\le4$。更一般地，`free_of_zero_of_le_four` 只需 $β>0$ 和 $m_*=0$。第二题的 `critical_stationary_unique` 仍需比较态平移不变。`00889db` 在原生 Lean 中核过原题加维数界及 $N=3,4$ 两个实例，24 个模块的 115 个声明来源与公理均已核验。

## 中心平面

自有稿 `65ca409` 的 `work/center-plane/diamond.md` 第 (1) 式和 `dafc055` 的 `short.md` 已在平移不变 Gibbs 态唯一时接通。以下两个目录都在 `QFTModel.ONModel3D.StatisticalMechanics` 下。

* [Law](../../../ONModel3D/StatisticalMechanics/LayerChain/Law.lean) 的有限层链准确保留一片和相邻两片的分布。[Logarithm](../../../ONModel3D/StatisticalMechanics/LayerChain/Logarithm.lean) 与 [Comparison](../../../ONModel3D/StatisticalMechanics/LayerChain/Comparison.lean) 对数密度比较只损失表面项。[Classes](../../../ONModel3D/StatisticalMechanics/LayerChain/Classes.lean) 以固定有限商给窗口着色，[Approximation](../../../ONModel3D/StatisticalMechanics/LayerChain/Approximation.lean) 由 DLR 残差和唯一性证明内半盒均匀取根的全列收敛。[Formula](../../../ONModel3D/StatisticalMechanics/LayerChain/Formula.lean) 与 [Uniform](../../../ONModel3D/StatisticalMechanics/LayerChain/Uniform.lean) 以条件期望的 $L^1$ 收敛控制随根变化的横片。[Markov](../../../ONModel3D/StatisticalMechanics/LayerChain/Markov.lean) 的 `LayerChain.three_layer_markov` 在任意固定实数 $β$ 证明给定中间整面后上下相邻两层条件独立，两侧连续测试都可再读中间面。取根只用于参考态的这个性质。
* [Reflection](../../../ONModel3D/StatisticalMechanics/CenterPlane/Reflection.lean) 把包含镜面的反射正性传给任意居中自由盒聚点。[GramEquality](../../../ONModel3D/StatisticalMechanics/CenterPlane/GramEquality.lean) 和 [Comparison](../../../ONModel3D/StatisticalMechanics/CenterPlane/Comparison.lean) 给出法向权重的条件均值比较与取等。[Cancel](../../../ONModel3D/StatisticalMechanics/CenterPlane/Cancel.lean) 用反向旋转抵消下侧权。[Transfer](../../../ONModel3D/StatisticalMechanics/CenterPlane/Transfer.lean) 和 [Advance](../../../ONModel3D/StatisticalMechanics/CenterPlane/Advance.lean) 在恢复楔形区域时保留同一个平面可测比值。这里没有要求比较态本身平移不变或满足整面 Markov 性。
* [Rigidity](../../../ONModel3D/StatisticalMechanics/CenterPlane/Rigidity.lean) 用球内极小值、向内展开和奇偶平均证明球面指数核的法向取等。[Diagonal](../../../ONModel3D/StatisticalMechanics/CenterPlane/Diagonal.lean) 用单点旋转读出斜边两条未读键的合力切向分量。[Backward](../../../ONModel3D/StatisticalMechanics/CenterPlane/Backward.lean) 在每个已给平面构形上补齐横向自旋，[Completion](../../../ONModel3D/StatisticalMechanics/CenterPlane/Completion.lean) 由归一化截面测试把取等传回整面。[Diamond](../../../ONModel3D/StatisticalMechanics/CenterPlane/Diamond.lean) 的 `CenterPlane.eq_of_perpendicular` 只要求两张互相垂直的中心面各自同律，比较态关于两面都反射不变且反射正。
* [Result](../../../ONModel3D/StatisticalMechanics/CenterPlane/Result.lean) 的 `CenterPlane.convergesOn_iff_plane` 允许任意趋于无穷的整数半径序列。对 $N\ge2$，`CenterPlane.critical_free_iff_plane` 把临界自由盒全列收敛到 `isotropicState` 等价为一张指定中心坐标面上全部固定有限窗的收敛。`CenterPlane.exists_unique_critical_free_state_of_plane` 保留单面前提。提交 `766026b` 已覆盖两个目录共 86 个模块的 411 个具名声明，逐项核验类型、来源和公理。另用 $N\ge5$ 原题加单面输入、$2\le N\le4$ 从既有全列极限反推单面输入作严格类型检查。

## 自由柱的中心熵差

自有稿 `229f800` 的 `work/ising-ii/prism/bridge.md` 给出另一条充分条件。横截面取半径 $n+1$ 的自由正方形，柱端距为 $2n+2$。以下均在 `QFTModel.ONModel3D.StatisticalMechanics.Prism` 下。

* [Spin](../../../ONModel3D/StatisticalMechanics/Prism/Spin.lean) 把层内权重均分到转移核两端。[Bonds](../../../ONModel3D/StatisticalMechanics/Prism/Bonds.lean) 与 [Ends](../../../ONModel3D/StatisticalMechanics/Prism/Ends.lean) 从普通自由边界的逐键配分直接识别任意切口的相邻片律。[Likelihood](../../../ONModel3D/StatisticalMechanics/Prism/Likelihood.lean) 的 `Transfer.gain` 是延长左端一层的似然，`Transfer.loss` 是相邻两位置的相对熵之差。[Budget](../../../ONModel3D/StatisticalMechanics/Prism/Budget.lean) 的 `spin_sum_loss_le` 给出全部差的和至多 $2β|B|$，其中 $B$ 为横截面。
* [Bridge](../../../ONModel3D/StatisticalMechanics/Prism/Bridge.lean) 的 `Transfer.bridge` 与 `Transfer.variation` 使用正性和可逆性。[Center](../../../ONModel3D/StatisticalMechanics/Prism/Center.lean) 的 `center_test_bound` 控制 $(-1,0)$ 与 $(0,1)$ 两对中心片的读数差。若测试绝对值不超过 $M$，差的平方至多 $8M^2$ 乘 `middle N hβ k n`。[Stationary](../../../ONModel3D/StatisticalMechanics/Prism/Stationary.lean) 用相邻两层恢复和立方对称，沿任何趋于无穷的半径序列只需一个轴的中心熵差趋零。
* [Criterion](../../../ONModel3D/StatisticalMechanics/Prism/Criterion.lean) 的 `exists_unique_critical_free_state_of_middle` 已在 `2d6f299` 核对临界参数、原题存在唯一量词及公理，并复查在 $N\ge5$ 直接写出 $D_n-D_{n+1}$ 的类型，以及从该输入到单面判据的连接。这里需要指定位置的熵差趋零。总和界不能代替这个输入。

## 自由柱的半整数采样

自有稿 `229f800` 的 `work/ising-ii/prism/layer.md` 第 31–78 行及 `sampling.md` 已按普通自由端、长度计键的约定接入。固定坐标轴 $k$，令 $P_L(n)$ 为半径 $L$ 的横截面上 $n+1$ 层的对数配分。[Rate](../../../ONModel3D/StatisticalMechanics/Prism/Spectrum/Rate.lean) 的 `Spectrum.Rate` 只需有整数 $r_L\to\infty$ 最终满足 $r_L<L$，并且

$$
\frac{P_L(2L+2r_L)+P_L(2L-2r_L)-2P_L(2L)}{2r_L}
 -2\log r_L\longrightarrow-\infty .
$$

* [Tensor](../../../ONModel3D/StatisticalMechanics/Prism/Spectrum/Tensor.lean) 和 [Local](../../../ONModel3D/StatisticalMechanics/Prism/Spectrum/Local.lean) 用核的 Cauchy 不等式及偏积分给出与总截面无关的插入界。[Cyclic](../../../ONModel3D/StatisticalMechanics/Prism/Spectrum/Cyclic.lean) 通过固定 Ising 依赖 `556d5061` 的 `HankelPositive.exists_hausdorff_measure` 表示缩放后的配分矩。[Representation](../../../ONModel3D/StatisticalMechanics/Prism/Spectrum/Representation.lean) 与 [Interpolation](../../../ONModel3D/StatisticalMechanics/Prism/Spectrum/Interpolation.lean) 在首尾向量生成的循环子空间延拓双线性型，[Pressure](../../../ONModel3D/StatisticalMechanics/Prism/Spectrum/Pressure.lean) 的实指数插值包含谱在零点有原子的情形。[Cube](../../../ONModel3D/StatisticalMechanics/Prism/Spectrum/Cube.lean) 精确识别半整数 $j+1/2$ 所读的两层是 $j,j+1$。
* [Strip](../../../ONModel3D/StatisticalMechanics/Prism/Sampling/Strip.lean) 与 [Moments](../../../ONModel3D/StatisticalMechanics/Prism/Sampling/Moments.lean) 由移线和 Fourier 反演读出平滑后的矩。[Truncation](../../../ONModel3D/StatisticalMechanics/Prism/Sampling/Truncation.lean) 只在实轴截断正弦级数。[Quadrant](../../../ONModel3D/StatisticalMechanics/Prism/Quadrant.lean) 与 [Spectral](../../../ONModel3D/StatisticalMechanics/Prism/Sampling/Spectral.lean) 用四象限增长界和支撑避开的测试定位极限。[Limit](../../../ONModel3D/StatisticalMechanics/Prism/Sampling/Limit.lean) 在同一子列处理平移后的所有测试，[Point](../../../ONModel3D/StatisticalMechanics/Prism/Sampling/Point.lean) 与 [Localization](../../../ONModel3D/StatisticalMechanics/Prism/Sampling/Localization.lean) 用 Fourier 积分范数和缩放证明该泛函由原点取值决定。[Constant](../../../ONModel3D/StatisticalMechanics/Prism/Sampling/Constant.lean) 的 `Sampling.Samples.exists_constant` 证明两侧半整数样本全都收敛到同一常数，前提包括各固定样本已有极限。
* `Spectrum.Rate.stationary` 对给定半径子列的每个自由聚点证明全平移不变。[Threshold](../../../ONModel3D/StatisticalMechanics/Prism/Spectrum/Threshold.lean) 中的 `rate_of_gap` 和 `rate_of_end_bound` 分别接入一阶差分和端部交比的上界。取 $r_L=\lfloor L/2\rfloor$ 时，只需一项有限交比
  $$
  \frac{P_L(L)+P_L(3L)-2P_L(2L)}{L}-2\log L\longrightarrow-\infty .
  $$
  [SamplingCriterion](../../../ONModel3D/StatisticalMechanics/Prism/SamplingCriterion.lean) 的 `exists_unique_critical_free_state_of_cross` 和 `exists_unique_critical_free_state_of_secant` 证明任一对应输入在临界温度、$N\ge2$ 下给出原题。已在 `ece0a78` 按 $N\ge5$ 展开 $L,2L,3L$ 三个长度核型。采样及谱表示共 66 个模块、253 个声明，均核过来源与公理。$O(L\log^2 L)$ 的交比上界还不足以推出此处所需的极限。

## 平行层的法向极限

自有稿 `229f800` 的 `work/ising-ii/lateral.md` 和 `work/os/vector/surface.md` 给出平行层论证。已核 `b20d2cd` 的 [Result](../../../ONModel3D/StatisticalMechanics/Lateral/Result.lean)。若 $N\ge2$，临界 Gibbs 态 $\mu$ 具有两条在同一个坐标面内且整线性无关的平移周期，则 `critical_normal_limit` 给出沿该面法向趋于正、负无穷时的平移弱极限，二者都等于平移不变参考态 $\pi$。这里的周期不必是单位向量。任意正逆温度若 $m_*=0$，用 `normal_limit_of_zero`。

* [Rayleigh](../../../ONModel3D/StatisticalMechanics/Lateral/Rayleigh.lean)、[Buffer](../../../ONModel3D/StatisticalMechanics/Lateral/Buffer.lean) 和 [Root](../../../ONModel3D/StatisticalMechanics/Lateral/Root.lean) 在固定截面上用长柱的两端配分函数比控制局部插入，先送两端到无穷远，再作空间平均。[Operator](../../../ONModel3D/StatisticalMechanics/Lateral/Operator.lean) 和 [Packing](../../../ONModel3D/StatisticalMechanics/Lateral/Packing.lean) 控制反对称插入。[Bound](../../../ONModel3D/StatisticalMechanics/Lateral/Bound.lean) 的 `probe_bound` 用窗口相对熵控制平移响应的平方和。普通面积上界已够推出法向平方可和。[Detection](../../../ONModel3D/StatisticalMechanics/Lateral/Detection.lean) 与 [Limit](../../../ONModel3D/StatisticalMechanics/Lateral/Limit.lean) 把响应消失转为聚点的平移不变性。
* 对任意两条整线性无关的周期，若另有中心盒内 $D(\mu\Vert\pi)=o(L^2)$，则 `critical_eq_of_subarea` 给出 $\mu=\pi$。该额外输入仍须证明。以上 37 个模块的 156 个声明已核来源与公理。

## 反向熵判据

* [Result](../../../ONModel3D/StatisticalMechanics/LayerBridge/Result.lean) 的 `critical_eq_of_reverseRate` 在 $N\ge2$ 临界点，给定 [Rate](../../../ONModel3D/StatisticalMechanics/LayerBridge/Rate.lean) 的 `ReverseRate` 后，证明任意对两条坐标轴单位平移不变的 Gibbs 态等于 $\pi$。设截面为 $B$，层转移为 $T$，间隔为 $r+1$ 条键。[Row](../../../ONModel3D/StatisticalMechanics/LayerBridge/Separation/Row.lean) 把输入精确写成先抽 $x\sim\pi_B$ 再取 $\pi_B$ 对密度 $T^{r+1}(x,y)^2/T^{2r+2}(x,x)$ 的相对熵。要求给定任意 $\epsilon>0$，存在一个 $r$ 使全部充分大的截面上，该平均熵至多 $\epsilon |B|$。
* [Trial](../../../ONModel3D/StatisticalMechanics/LayerBridge/Trial.lean)、[Lower](../../../ONModel3D/StatisticalMechanics/LayerBridge/Lower.lean) 与 [Speed](../../../ONModel3D/StatisticalMechanics/LayerBridge/Speed.lean) 用平稳单步条件律作有限链试验，只在固定截面上送链长到无穷。原始有限片过程无需满足 Markov 性。[Comparison](../../../ONModel3D/StatisticalMechanics/LayerBridge/Comparison.lean) 和 [PressureTest](../../../ONModel3D/StatisticalMechanics/LayerBridge/PressureTest.lean) 用两端固定的传递核给上界，[Approximation](../../../ONModel3D/StatisticalMechanics/LayerBridge/Approximation.lean)、[Difference](../../../ONModel3D/StatisticalMechanics/LayerBridge/Difference.lean) 以平移网格和相互分离的方块控制边缘项。[Criterion](../../../ONModel3D/StatisticalMechanics/LayerBridge/Criterion.lean) 汇合两侧估计。至 `bc839a9` 共 42 个模块、144 个声明。
* [Density](../../../ONModel3D/StatisticalMechanics/LayerBridge/Separation/Density.lean) 在侧壁内用 DLR 得到两层和三层连续密度的比较。[Diagonal](../../../ONModel3D/StatisticalMechanics/LayerBridge/Separation/Diagonal.lean) 在相同端点上取对数，两层的上界参考与三层的下界参考可以不同。[Rate](../../../ONModel3D/StatisticalMechanics/LayerBridge/Separation/Rate.lean) 的 `Products.reverseRate` 先固定间隔，再送边长到无穷。[Result](../../../ONModel3D/StatisticalMechanics/LayerBridge/Separation/Result.lean) 的 `critical_eq_of_products` 仍需乘积密度比较。至 `152ac578` 的分离层部分已核 13 个模块、38 个声明。

## 齐向角的有限块比较

自有稿 `9ae63a7` 的 `work/os/vector/patch.md` 第 7–56 行和 `bridge.md` 第 85–95 行。[Result](../../../ONModel3D/StatisticalMechanics/LayerBridge/Patch/Result.lean) 的 `aligned_entropy`、`common_entropy` 在 $\beta>0$、$m_*=0$ 的任意平移不变 Gibbs 态下，分别处理固定齐向外角和独立均匀公共外角。对任意 $\epsilon>0$，当边距 $w$ 充分大时，任意有限观测集 $B$ 与对每个 $x\in B$ 包含 $x+Q_w$ 的域 $D$ 都满足双向 [Transfer](../../../ONModel3D/StatisticalMechanics/LayerBridge/Patch/Transfer.lean) 中的 `TestBound`，误差为 $\epsilon |B|$。测试为只读 $B$ 的任意连续实函数。至 `ab1d440` 共 49 个模块、238 个声明，均核过来源与公理。

* [Cover](../../../ONModel3D/StatisticalMechanics/LayerBridge/Patch/Cover.lean) 对所有偏移求平均，选出相互隔开的块。[Free](../../../ONModel3D/StatisticalMechanics/LayerBridge/Patch/Free.lean) 对两种符号分别施加正负边界夹逼。[Sensitivity](../../../ONModel3D/StatisticalMechanics/LayerBridge/Patch/Sensitivity.lean) 在单点变动时只计该点所在块的测试振幅。[Reading](../../../ONModel3D/StatisticalMechanics/LayerBridge/Patch/Reading.lean) 用平方幅度的随机序和 $b(t)=\sqrt t-\sqrt{1-t}$ 控制误差。[Delta](../../../ONModel3D/StatisticalMechanics/LayerBridge/Patch/Delta.lean) 直接取居中盒的平均读数减其下确界，不在零半径处作除法。
* [Vanishing](../../../ONModel3D/StatisticalMechanics/LayerBridge/Patch/Vanishing.lean) 用真实外部振幅的正边界磁化支配缩小一层后的读数。[Estimate](../../../ONModel3D/StatisticalMechanics/LayerBridge/Patch/Estimate.lean) 把固定块的连续读数经 `Hidden.Retains` 传回平稳态。[Assembly](../../../ONModel3D/StatisticalMechanics/LayerBridge/Patch/Assembly.lean) 和 [Control](../../../ONModel3D/StatisticalMechanics/LayerBridge/Patch/Control.lean) 给出一致误差，先固定足够大的块长，再选边距。
* [Chord](../../../ONModel3D/StatisticalMechanics/LayerBridge/Patch/Chord.lean) 与 [LogRatio](../../../ONModel3D/StatisticalMechanics/LayerBridge/Patch/LogRatio.lean) 证明边缘角密度的对数单点弦长常数至多 $6|\beta|$。[Ratio](../../../ONModel3D/StatisticalMechanics/LayerBridge/Patch/Ratio.lean) 对归一化对数比应用测试估计。[Jensen](../../../ONModel3D/StatisticalMechanics/LayerBridge/Patch/Jensen.lean) 先对投影取平均，[Transfer](../../../ONModel3D/StatisticalMechanics/LayerBridge/Patch/Transfer.lean) 用连续测试和其指数分别传递两个方向，[Common](../../../ONModel3D/StatisticalMechanics/LayerBridge/Patch/Common.lean) 对统一旋转取平均。此处只用了有限角积分。平行层的分离密度比较还需单独证明。

## 接续

本单元只负责把已有数学证明译成 Lean、补充标准引理和原生核验。未解的数学问题交由研究端处理，按本机自有稿件的提交、路径、段落与适用范围接收新论证。证明中不得假定待证结论，保持题面和来源隔离。

对 $N\ge2$，研究稿中的分类针对平移不变 Gibbs 态。平行层论证需要两轴平移不变。零场深内点比较覆盖 $N=2,3,4$。$N\ge5$ 的自由盒固定原点识别和 $N\ge2$ 的任意临界 Gibbs 态唯一性仍缺数学论证。单分量的正边界序不能直接用于一般球面自旋。单面判据尚缺 $N\ge5$ 的平面收敛。自由柱自有稿 `229f800` 的 `work/ising-ii/prism/bridge.md` 第 (1) 式仍需指定中心熵差趋零，`sampling.md` 末节仍需上述压强割线的界。

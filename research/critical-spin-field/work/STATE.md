# 临界自旋场的证明

[题面](../input/README.md) 的原名定理已通过原生 Lean 核验。正式证明提交为 `c1512a07f08e70d7d12915075d3e93f807268102`，入口为 [Result.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Result.lean)。

```lean
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Result

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

#check @exists_nonzero_qft_limit
#print axioms exists_nonzero_qft_limit
#check @exists_euclidean_mesh
```

对每个正整数 $N$，`exists_nonzero_qft_limit` 先固定[自发磁化起点](../../../ONModel3D/Definition.lean)的一个平移及内部正交不变的纯 Gibbs 态、同一正归一化函数和同一格点场。

* 给定任意消失格距序列，所有分量和混合词共用一条严格递增子列。极限场具有全混合矩，每个分量在任意非零实 Schwartz 窗上方差为正。联合 OS 数据、Wick 关系和 Wightman 表示使用同一场律和矩族。`exists_euclidean_mesh` 单独给出这条抽取结论的欧氏部分。
* 另有一条格距列使同一表示中各分量的 Wightman 二点分布均非零。任意给定格距列的结论允许实时间二点退化。

证明不假设全体 Gibbs 态唯一、不同临界阈值相等或非高斯性。

## 分量数

[Scalar/Result](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Scalar/Result.lean) 的 `exists_nonzero_qft_limit_one` 已无条件证明 $N=1$。它沿用给定格距、正单位与非零弱极限的旧标量重构，再由同一矩族和核唯一性识别一标签字段。已与两分量模块共同导入并按题面在 $1$ 的实例核型。

[PlanarQFT](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/PlanarQFT.lean) 的 `exists_nonzero_qft_limit_two` 已无条件证明题面在 $N=2$ 的完整实例。以 `XY.criticalState.val` 为同一临界纯 Gibbs 态，在每条给定的消失格距列中，两分量共用一条严格子列和同一组场律、混合矩、OS、Wick 与 Wightman 数据，另有一列的两个分量 Wightman 二点均非零。原生单文件直接导入后已用题面函数在 $2$ 的实例核型，公理仅标准三项。

对 $N\ge3$，[Result](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Result.lean) 的 `IsLowerLimit.qft` 以题面临界逆温度的严格下侧聚点为格点态。由 `zeroPhase_of_three`、`IsLowerLimit.pure`、`IsLowerLimit.spinInput` 和 `IsLowerLimit.linear` 获得纯性、反射、荷源估计和易感性增长。[JointQFT](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/JointQFT.lean) 的 `JointMeshLimit.spinLimit` 在每个已抽出的联合极限上闭合重构。`ReflectedSpinInput.qft` 对一般 $N$ 只需格点态输入和易感性线性增长，使用相同的正单位与格点场。

## 格点场

* [Lattice](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Lattice.lean) 的 `exists_unique_latticeField` 对任意正单位给出唯一的[题面场](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Definition/Lattice.lean)。取 $R=1/a$ 和零中心，对已有的强对偶格点和做标量乘法。每个格距下映射连续，求和恒等式逐构型、逐测试成立。
* `IsLatticeField.integrable` 证明任意自旋律在每个格距下的任意连续实值场观测都可积。`integrable_product` 和 `mixedMoment_map` 给出全混合矩及其自旋积分公式。`integral_zero` 证明平移不变且磁化为零时所有向量测试的均值均为零。

## 方差单位

* [Mesh](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Mesh.lean) 取 $n=\max(1,\lfloor 1/a\rfloor)$，任意正格距都满足 $1/n\le 2a$。`card_tile_le` 与 `sub_mem_box_of_tile` 控制块的大小和块内位移。`abs_sample_le` 在所有格距用同一可和块权和同一连续实 Schwartz 半范数控制采样。
* [Susceptibility](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Susceptibility.lean) 直接使用[自旋点积二点函数](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/TwoPoint.lean)，令 $X_n=\sum_{x\in Q_n}g(x)$。在 $g\ge0$ 时 $X_n\ge1$，`varianceUnit` 令 $a^3z(a)=(n^3X_n)^{-1/2}$，`hasSum_component` 给出同一个格点场逐分量的求和公式。$a\le1$ 时 $n=\lfloor 1/a\rfloor$，对粗网格的延拓不影响消失网格极限。

* [Block](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Block.lean) 从平移不变性和 $g\ge0$ 得到 `spinForm_sample_le`。每块的行和至多为 $X_n$，故归一化后块内二阶矩由最大系数控制，块间用向量值 $L^2$ 三角不等式。
* [Cutoff](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Cutoff.lean) 对固定格距逐构型去掉空间截断，`tendsto_integral_cutoff` 允许对单个分量读数取任意连续实函数。
* [Covariance](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Covariance.lean) 的 `integral_component_sq_le` 在所有正格距给出统一二阶矩界。`exists_weak_subseq_of_nonneg` 只需平移不变和点积二点非负，即可对上述单位和任意格距列取得向量场共同弱收敛子列。

## 共同子列

* [Component](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Component.lean) 将强对偶向量场连续拆成各分量并连续合成，`assemble_component` 与 `component_assemble` 证明两个方向互逆。
* [Hermite](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Hermite.lean) 的 `exists_hermite_encoding` 从实测试的连续半范数协方差上界获得紧的编码律族和一个连续解码映射。对序列中每个律，解码复合编码几乎处处为恒等映射。
* [Compactness](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Compactness.lean) 的 `exists_weak_subseq` 允许每个分量有各自的连续半范数和统一于序列的二阶矩上界。将原联合律推到编码空间的有限乘积，应用一次 Prokhorov 定理，再连续合成，得到整个向量场共用的严格子列及强对偶上的弱极限。没有假定各分量独立。

* [Moment](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Moment.lean) 的 `hasFieldLimit_of_even_moments` 将各分量逐测试的偶矩上界转为任意阶向量测试乘积的二阶矩上界，由截断得到原弱收敛序列上的全混合矩收敛。
* [Euclidean](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Euclidean.lean) 的 `exists_euclidean_subseq` 固定临界纯态和格点场，在下述矩估计下对每条给定消失网格取得共同严格子列、`HasFieldLimit` 与 `IsNondegenerate`。内部正交不变性蕴含零磁化。方差下界在抽取后逐窗使用，因此不需要为测试另选子列。联合矩分布与重构沿用该子列上的极限场。

## 高阶矩

* [Pressure](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Pressure.lean) 的 `HasComponentPressure` 是对每个有限集和任意有符号系数的同一分量压强上界。向量源上界可推出它。由分块估计和去截断，`integral_exp_le` 保留了 $1/(2N)$ 的指数系数。
* [Even](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Even.lean) 和 [Extraction](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Extraction.lean) 在上述压强上界、平移不变及 $g\ge0$ 下证明 $\mathbb E|\Phi_a^i(f)|^{2m}\le 2(4em)^m(Cp(f))^{2m}$。常数不依赖分量和格距，并且同一界传到极限。`HasComponentPressure.exists_fieldLimit_subseq` 取得全混合矩。`HasComponentPressure.exists_euclidean_subseq` 对临界纯态另需逐窗方差下界。

## 单轴压强

* [Plane](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Plane.lean) 构造两分量旋转。[Ward](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Ward.lean) 的 `IsSpinSymmetric.ward` 在旋转不变积分中对角度求导。任意有限实权的两个分量和 $X,Y$ 满足 $\nu(Xe^{tX})=t\nu(Y^2e^{tX})$，无须先得纯性。
* [Slope](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Slope.lean) 和 [Transverse](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Transverse.lean) 对同一正同轴倾斜律，将纵向协方差逐项不超过横向二点的比较相加，得到对数矩母函数 $F$ 的不等式 $tF''(t)\le F'(t)$。由 $F'(t)/t$ 不增和零点导数得精确的 $F(1)\le F''(0)/2$。
* [Source](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Source.lean) 用单项式非负性处理有符号系数。`componentPressure_of_periodic_limit` 允许温度沿周期逼近而变。主链现在从双荷源直接获得实方向的压强界。

* [AmplitudeGrid](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/AmplitudeGrid.lean) 把任意单点振幅先验的有限乘积离散化。[AmplitudeFKG](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/AmplitudeFKG.lean) 复用 `NonzeroQFT.SelectionAssociationFinite` 的有限格 FKG，沿网格积分收敛给出连续振幅的正关联及方向相反时的负关联。

* [CouplingOrder](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/CouplingOrder.lean) 沿两条耦合路径比较对数配分函数的导数。[SignResponse](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/SignResponse.lean) 复用 `NonzeroQFT.Griffiths` 的有限符号系统二阶不等式。[AmplitudeCoupling](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/AmplitudeCoupling.lean) 证明逐键振幅耦合的增量比较。[SignBlock](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/SignBlock.lean) 给出符号系统配分函数的格条件与任意重数单项式条件读数的单调性。

* [PlanarAmplitude](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/PlanarAmplitude.lean) 和 [PlanarAverage](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/PlanarAverage.lean) 由各点独立的坐标反射平均得到振幅乘积先验，不需球面密度公式。[PlanarMoment](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/PlanarMoment.lean) 和 [PlanarComparison](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/PlanarComparison.lean) 分解给定振幅的符号积分，由 `AmplitudeGrid.opposite` 得任意有限非负耦合图上的两轴乘积负相关，允许自环和重复标号。

* [OppositeAxes](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/OppositeAxes.lean) 将两分量比较传到周期商及弱极限。[AxisPowers](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/AxisPowers.lean) 处理有限非负系数的卷积幂。[Ward](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Ward.lean) 的 `ward_function` 同时给出指数型和幂函数恒等式。[AxisWick](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/AxisWick.lean) 从任意一对正交轴的乘积比较得到精确偶矩递推，经 `componentPressure_of_wick` 得全分量压强界。

* [SourceFold](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/SourceFold.lean) 按周期投影的纤维求和。给定任意一对分量的 `Charge.HasPairBound`，由等源特例推出全分量有符号压强界。`pressure_of_dyadic_pair` 沿变温弱收敛传递，不要求投影在源支撑上单射。

## 联合矩分布

* [Weight](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Weight.lean) 和 [Factorial](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Factorial.lean) 用压强界控制两种符号的衰减权读数。`integral_decay_product_le` 给所有阶数、分量词及截断共用的 $A(n!)^2$ 上界。
* [Joint](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Joint.lean) 在每个有限空间截断上展开带标签的联合测试，保留重合点。先在每个格距送中心立方盒至无穷，再沿既定网格取极限。`tendsto_jointSum_tensor` 在乘积测试上恢复原场律的混合矩。
* [Growth](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Growth.lean) 和 [Distribution](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Distribution.lean) 在平移不变、格点单项式非负和有限源压强上界下构造 `MomentFamily`。一条共同的超滤子用于全部阶和标签，`JointConvergence.represents` 将其接入同一个 `HasFieldLimit`。`RepresentsMoments.normalized` 与 `JointConvergence.growth` 给出题面零阶归一化及 OS II 增长界，参数 $s=4,\gamma=2$，在未限制到对角平坦测试前已有同一上界。

* [Symmetry](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Symmetry.lean) 的 `JointConvergence.symmetric` 同时置换标签与测试变量。`JointConvergence.reality` 从格点立方对称性得到同时反射时间与共轭的实性。
* [Word](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Word.lean) 和 [Reflection](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Reflection.lean) 的 `JointConvergence.positive` 从格点的实值有限正时间读数反射正性及立方对称得到 `JointReflectionPositive`。单个多项式包含全部阶、所有分量词及空词，因而保留交叉项。

* [Infinite](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Infinite.lean) 在固定格距对任意联合 Schwartz 测试去掉空间截断。[Motion](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Motion.lean) 允许网格变化时测试函数同时在 Schwartz 拓扑收敛，并证明全部有符号坐标置换不变。[Translation](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Translation.lean) 的 `JointConvergence.translation` 给出所有连续平移不变，`euclidean_of_rotation` 将题面欧氏不变性归约到正旋转。

* [Tensor](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Tensor.lean) 抽取自有 `IsingI.Cluster` 的 Hermite 展开论证，得到包含空词的实张量稠密性。[Density](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Density.lean) 的 `RepresentsMoments.unique`、`exists_joint_limit` 与 `JointConvergence.full_lattice` 去掉超滤子选择。只要同一网格有场极限且格点律满足上述矩输入，整个网格上每个标签词的全格点和都收敛到由场律唯一确定的联合分布。

## 非零读数

* [Internal](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Internal.lean) 用内部正交群的换位及坐标平方和，证明每个分量的有限加权和二阶矩恰等于点积二次型除以 $N$。
* [Probe](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Probe.lean) 的 `plateau_limit_lower` 对任意满足题面临界态条件且 $g\ge0$ 的律，证明每个方差单位场极限在同一个紧支光滑平台探针上的各分量方差至少为 $1/N$。关键是保留 $x,d\in Q_n$ 对应的全部 $(x,x+d)$。`limit_ne_dirac` 排除零场。该探针不保证全部有符号测试正方差，也不排除纯接触二点项。

* [Riemann](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Riemann.lean) 对受任意实 Schwartz 窗绝对值支配的连续复函数证明网格积分收敛。[Wave](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Wave.lean) 将角频率变换接入保体积坐标转换及 Fourier 反演。[WindowMass](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/WindowMass.lean) 的 `exists_windowMass_pos` 给出非零有符号窗的正频率球质量，`windowMass_le_of_tendsto` 给出两次极限所需的 Fatou 界。

* [Frequency](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Frequency.lean) 的 `windowMass_finiteTransform` 给出 $p=a\xi$ 换元后的精确因子 $(na)^3X_n$。[LowFrequency](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/LowFrequency.lean) 的 `LowFrequencyBound.nondegenerate` 从有限格点三角多项式的局部 Parseval 下界推出同一场极限满足 `IsNondegenerate`。先去掉空间截断，再送网格趋零。该低频界沿格点律的弱收敛闭合。

* [Spectrum](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Spectrum.lean) 为点积谱密度证明有限 Parseval 等式。[AxialProfile](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/AxialProfile.lean) 使用 `infrared/scale.md` 式 (4) 的轴向上下比较及 $F$ 递减、$t^2F$ 递增。[Fejer](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Fejer.lean)、[InverseSquare](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/InverseSquare.lean) 与 [FejerBound](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/FejerBound.lean) 证明 $X_n\le C F(1/n)$ 及 `AxialProfile.lowFrequency`。常数统一，输入为点积核非负、单周期支撑的谱密度及轴向比较。下文的 `CellProfile` 从格点反射正性等条件导出这一输入。

* [Layer](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Layer.lean) 和 [Direction](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Direction.lean) 用任意横向实系数，证明坐标和面对角子格的全部平移 Hankel 形式非负。[LayerMixing](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/LayerMixing.lean) 将自有 `HankelPositive.exists_hausdorff_measure` 接到这些序列，并由零场混合性排除 $t=1$ 原子。横向频率的条件测度由下文 `ConditionalMode` 处理。

* [Poisson](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Poisson.lean) 用圆均值公式识别核的全部非负整数 Fourier 系数。[PoissonComparison](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/PoissonComparison.lean) 与 [PoissonMixture](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/PoissonMixture.lean) 得到混合密度的可积性、偶性、递减及乘频率平方递增。[AngularMeasure](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/AngularMeasure.lean) 的 `axis_density`、`diagonal_density` 适用于每个有限横向读数。

* [TorusMode](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/TorusMode.lean) 以全部字符矩唯一确定有限环面测度。[Overlap](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Overlap.lean)、[Periodogram](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Periodogram.lean) 和 [Bochner](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Bochner.lean) 按自有稿 `infrared/sharpness/extension.md` 的谱概率测度盒构造（`2aa4983`），对任意平移不变格点态得到 `exists_unique_spin_spectral_measure`。此步不要求二点可和、谱绝对连续或无原子。

* [ModeOrder](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/ModeOrder.lean) 和 [ModeTest](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/ModeTest.lean) 用两有限测度之和上的 $L^2$ 稠密性消去横向三角多项式测试。[HankelTest](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/HankelTest.lean) 的 `hankel_ae_of_mode_tests` 先对每个矩阵大小取可数稠密系数，再把全部实权的正性放在同一个满测集上。

* [FrequencyFrame](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/FrequencyFrame.lean) 给出任意两切一法坐标上的字符矩推前公式，允许面对角的二重覆盖。[FrameReflection](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/FrameReflection.lean) 与 [FramePolynomial](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/FramePolynomial.lean) 将任意横向复三角多项式的平方模加权矩化为两份实层关联。[ConditionalMode](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/ConditionalMode.lean) 和 [ConditionalDensity](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/ConditionalDensity.lean) 由此对几乎每个横向频率证明法向条件字符矩为实且 Hankel 正。混合性使这些条件矩的非负极限几乎处处为零，故其矩由一维 Poisson 混合密度表示。

* [Angle](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Angle.lean) 核对角频率与概率 Haar 归一化。[PhaseLaw](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/PhaseLaw.lean) 用字符矩识别原条件律，推出法向绝对连续。[TorusDensity](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/TorusDensity.lean) 的 `RepresentsSpinCorrelation.absolutelyContinuous` 依次投影三个坐标，证明三维谱测度相对于整个对偶环面的 Haar 测度绝对连续。输入是同一格点态的 `IsReflectionPositiveState` 和 `IsSpinSymmetric`。

* [CellSpectrum](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/CellSpectrum.lean) 将环面密度拉回角频率胞，并按 $(2\pi)^{-3}$ 归一化。`RepresentsSpinCorrelation.spinSpectrum` 验证实密度的全部格点 Fourier 系数、非负性与可积性。`cellDensity_support` 给出胞外为零。

* [AngleNorm](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/AngleNorm.lean) 和 [FrameDerivative](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/FrameDerivative.lean) 将条件角密度与横向边缘密度相乘，识别同一个 Radon–Nikodym 导数。由 [Slice](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Slice.lean) 和 [FrequencyRatio](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/FrequencyRatio.lean) 的保测坐标交换，`RepresentsSpinCorrelation.compare_ae` 给出几乎所有频率对的三坐标比值界，包含角度的绝对值。

* [OffAxis](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/OffAxis.lean) 和 [RegularSpectrum](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/RegularSpectrum.lean) 按 `infrared/sharpness/extension.md` 的离轴延拓，在满测集上固定比较，再取比值上界的下确界。得到离坐标平面连续且唯一的密度代表、逐点比值界与绝对角度单调性。

* [HalfTurn](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/HalfTurn.lean)、[DiagonalFrame](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/DiagonalFrame.lean) 与 [DoubleCover](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/DoubleCover.lean) 构造斜子格频率同态的可测截面，证明保 Haar 概率和双原像公式。[DiagonalDensity](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/DiagonalDensity.lean) 的 `RegularSpectrum.diagonal_density` 将推前密度识别为两个相差半周期的原像密度的算术平均。

* [AngularShift](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/AngularShift.lean) 与 [DiagonalOrder](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/DiagonalOrder.lean) 沿斜向做保测平移，用连续性把法角严格增大的比较推广到两原像均离轴的每一点。[AngleMerge](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/AngleMerge.lean) 和 [DoubleMerge](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/DoubleMerge.lean) 证明两次合并估计。对任意坐标排列以及 $0<t,d\le1$，有 $f(t,d,d)\le4f(t/3,t/3,t/3)$。

* [TorusProfile](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/TorusProfile.lean) 用单调上确界取轴向极限。[CellProfile](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/CellProfile.lean) 对同一密度证明 `AxialProfile`，由此得到 `lowFrequency_of_reflection`。只需 `IsReflectionPositiveState`、自旋正交对称与二点非负，无须另给红外估计或可和性。
* [SignedWindow](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/SignedWindow.lean) 的 `IsCriticalSpinState.nondegenerate_of_reflection` 给出任意消失网格、任意已有方差单位场极限的全分量有符号实窗正方差。输入为同一临界态、二点非负、反射正性及混合性。`exists_joint_nondegenerate_subseq` 对任意 $N$ 将此结论接入同一网格的联合抽取，所需格点输入是 `IsCriticalSpinState`、`HasPositiveSpinMoments`、`HasComponentPressure` 与 `IsReflectionPositiveState`。

## 非接触与实时间

* [Record](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Record.lean) 的 `exists_half_drop` 取 $X_n^2/n$ 的纪录。仅有 $X_n\ge cn$ 即可令 $X_{\lfloor n/2\rfloor}\le 3X_n/4$ 沿严格增列成立。若二点有立方对称，正时间外半盒薄层就至少含 $X_n/24$。
* [Mixed](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Mixed.lean) 对混合乘积同时去掉空间截断，给出单分量二点积分的精确点积核公式。[Reflected](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Reflected.lean) 的 `positive_reflected_limit` 将该薄层的贡献传到所有分量共用的同一个紧支正时间探针与其时间反射的配对。
* [Nonzero](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Nonzero.lean) 的 `wick_two_ne_zero` 按分量词使用同一个联合 Wick 关系。把非零配对平移到严格有序正时间区域后，正向管域边界唯一性排除对应的零二点分布。`exists_nonzero_of_meshes` 从题面第一支、方差单位、二点非负与立方对称、磁化率线性下界推出第二支。该归约不提供第一支的重构。

## 周期选态

* [Monomial](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Monomial.lean) 用各格点各坐标的反射证明球面乘积先验下任意坐标单项式积分非负。[Expansion](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Expansion.lean) 对任意非负有限边耦合展开指数权，每条边插入两个坐标，保留全部混合矩的非负性。
* [Periodic](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Periodic.lean) 将非负性传给周期 Gibbs 律及局部弱极限。`exists_positive_periodic_limit` 和 `exists_critical_weak_subseq` 对每个正整数 $N$ 无条件给出体磁化起点一个平移不变、内部正交不变的 Gibbs 态，所有坐标单项式积分非负，同一方差单位下任意消失网格都有共同严格弱收敛子列。

* [Charge/PairBound](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Charge/PairBound.lean) 在任意有限交换群的周期商上给出两不同轴的双荷源界。定位使用 `c1b3915` 中按 Apache 2.0 许可适配的 [Prékopa–Leindler](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Charge/PrekopaLeindler.lean) 积分不等式，保留来源和归属。[PeriodicMesh](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/PeriodicMesh.lean) 的 `exists_periodic_mesh` 对 $N\ge2$ 无条件固定同一临界平移及正交不变 Gibbs 态、单位和场，沿每条消失网格再抽共同严格子列，给出居中场、全混合矩、联合时间反射正性、平台窗逐分量二阶矩不小于 $1/N$ 及非零场律。它不含纯性、任意非零有符号窗和全旋转。`IsLowerLimit.linear` 与 `IsLowerLimit.spinInput` 另给严格下侧路线消去荷源条件。

* [Bond](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Bond.lean) 的 `torusEnergy_affine` 与 `integral_torusLaw_affine` 允许平移后施加任意保持无向坐标步集合的群自同构。[Cubic](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Cubic.lean) 的 `cubic_torus`、`cubic_of_tendsto` 将有符号坐标置换的测度不变性传到任意周期聚点，`HasCubicSymmetry.twoPoint` 给出薄层估计所需的全部对称性。

* [Mirror](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Mirror.lean) 和 [Separation](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Separation.lean) 处理整面反射。给定固定层的自旋，`Mirror.integral_factor` 将两侧任意闭半边读数的非归一化积分分成两个同权积分。`Mirror.splits_of_bonds` 只要求能量反射不变、没有键直接连接两个开半边。`Mirror.integral_torusLaw_nonneg` 得到周期律上的实值反射正性。

* [Axis](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Axis.lean) 对三个坐标方向验证整面几何，包含跨周期边界的键。[TimePlane](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/TimePlane.lean) 的 `timeReflection_of_dyadic` 允许逆温变化。`exists_reflection_state` 对每个 $N$ 在 $\beta_c$ 给出同一平移不变、内部正交不变、格点立方对称、单项式非负且有时间反射正性的 Gibbs 态。这一步只提供周期聚点，严格下侧选态的纯性见下文。

* [LocalReflection](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/LocalReflection.lean) 从边缘律上的连续函数稠密性把反射不等式延拓到给定有限支撑上的全部实 $L^2$ 读数。[ReflectShift](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/ReflectShift.lean) 的 `axis_all_offsets` 与 `diagonal_all_offsets` 处理全部平行反射面，坐标方向只须验证过点与过键两种位置。

* [WholePlane](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/WholePlane.lean) 保留整面上的读数。[BondPlane](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/BondPlane.lean) 用两道切口的指数核和零位移周期权重恒等式。`axis_of_dyadic` 对平移不变的 dyadic 周期弱极限给出全部坐标反射的有限支撑 $L^2$ 不等式，近似逆温只需最终非负。

* [Skew](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Skew.lean) 与 [Diagonal](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Diagonal.lean) 按自有稿 `continuity/periodic.md` 末节编码斜周期商。$t=x_i+\varepsilon x_j$ 取模 $2L$，除 $x_j$ 外另两坐标取模 $L$。`eventually_injOn_skew` 证明局部最终单射。`diagonal_of_skew` 验证两层逐点固定、保键及镜像条件分解，把面对角整面反射正性传给相应弱极限。

* [CommonReflection](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/CommonReflection.lean) 用 `reflectionPositive_of_periodic` 将两种几何的同一平移不变纯 Gibbs 聚点接入最大相关库的 `IsReflectionPositiveState`。`isotropic_reflections` 用 `UniqueIsotropic.tendsto_torus` 给出识别两种极限的充分条件，此时所有反射不等式本身无需纯性。`reflectionPositive_of_isotropic` 再用纯性补齐混合性。

* [CriticalState](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/CriticalState.lean) 用相图端 `critical_classification_iff_isotropic` 接入临界分类。由 `criticalState_of_classification` 得到同一纯临界态、全阶非负单项式及全部反射。[PlanarState](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/PlanarState.lean) 复用 `fd3b68d` 的 `phase_diagram_two` 和 `XY.critical_stationary_unique`，给出无额外假设的 `planar_critical_input`、`planar_lowFrequency` 和 `planar_field`。两分量已固定同一态、方差单位和场，任意网格可抽弱收敛子列。若另有全矩收敛，则有符号窗非退化。

* [PlanarLimit](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/PlanarLimit.lean) 的 `planar_pressure` 已将周期图振幅比较传到 `XY.criticalState.val`。无额外假设的 `exists_planar_joint_subseq` 固定两分量临界纯态、同一正单位与格点场，任意消失网格上可抽取共同严格子列，同时给出强对偶场律收敛、全部混合矩、所有非零实窗的分量正方差、联合矩分布及反射正性。其末项由分离旋转推出全部 OS 公理。分离旋转现已由 `JointQFT` 接入。

* [Charge/Equator](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Charge/Equator.lean) 在有限图上给出两分量的双荷源界。[PlanarMesh](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/PlanarMesh.lean) 的 `planar_reflected_input`、`planar_linear` 和 `planar_mesh` 在同一个 `XY.criticalState.val` 上同时给出 $X_r\ge 2r/(12e^2\beta_c)$ 及任意消失网格的联合抽取，包含全部插入估计和分离区域的可测密度。

## 单分量

* [Tuple](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Tuple.lean) 展开有限加权自旋乘积，允许分量和格点重复。`HasPositiveSpinMoments.power_le_abs` 在自旋单项式积分非负时把有符号系数的矩控制归约到取绝对值后的系数。
* [WickBound](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/WickBound.lean) 用反号对称和双曲余弦的级数，把非负系数的有限 Wick 界转成有符号系数压强界。
* [IsingInput](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/IsingInput.lean) 的 `OneComponent.exists_state` 通过已有临界 Ising 唯一性、自由盒非负矩和 Wick 界，给出同一临界纯态的格点输入。
* [IsingLimit](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/IsingLimit.lean) 的 `scalar_reconstruction` 直接使用 `IsingI.every_subsequential_limit_is_qft`，保留给定格距列、归一化与非零弱极限。`reflected_of_scalar` 取同一标量重构已有的正时间反射配对。
* [OneJoint](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/OneJoint.lean) 的 `OneComponent.exists_joint_subseq` 组合通用抽取与上述标量接口。对 $N=1$ 无附加假设，用同一临界纯态、方差单位与场给出任意网格上的全混合矩、联合分布收敛、联合反射正性及非零场律，另有一条网格同时取得严格正的非接触反射配对。
* [OneComponent](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/OneComponent.lean) 的 `exists_nonzero_subseq` 和 [IsingRecord](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/IsingRecord.lean) 的 `exists_reflected_subseq` 是 `OneComponent.exists_joint_subseq` 的直接推论。有符号窗通用入口见 `SignedWindow`。`Scalar/Limit` 以同一标量极限识别一标签的全部字段。

## 联合抽取

* [JointLimit](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/JointLimit.lean) 的 `exists_joint_subseq` 适用任意 $N$，输入为同一临界纯态、非负单项式、压强界、立方对称与时间反射正性。它保留同一场律、同一标签矩族及全网格收敛。`JointConvergence.os_of_rotation_cluster` 将剩余两条 OS 要求明确为正旋转不变性和全 Schwartz 聚簇。

## 聚簇

* [WordProduct](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/WordProduct.lean) 将两个带标签多项式的乘积精确写成联合测试，平方模对应双倍词。[WordControl](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/WordControl.lean) 从统一衰减权证明测试在 Schwartz 拓扑趋零时，读数的极限二阶矩也趋零。该矩在整块平移下不变。
* [Cross](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Cross.lean) 将实最大相关界用于两个复读数的四对实坐标。[ClusterForm](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/ClusterForm.lean) 将有限格点协方差传到题面聚簇差，给出任意平移下一致的二阶矩控制。

* [ReadingRadius](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/ReadingRadius.lean) 将支撑半径和任意平移换算到格点距离。[CompactCluster](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/CompactCluster.lean) 对紧支撑联合测试用任意块最大相关界得到 $O(1/\|v\|)$ 聚簇。[Cluster](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Cluster.lean) 分别去掉两块的紧支撑条件。给定 `IsReflectionPositiveState`、单项式非负、压强界和上述联合收敛，`JointConvergence.cluster` 给出全部标签、全部阶及重复点在内的题面聚簇。`JointConvergence.os_of_rotation` 只再需正旋转不变性及同一场律的矩识别，即得 `IsOSMultiplet`。

## 接触项

* [BlockFourth](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/BlockFourth.lean) 由原尺度行和与单轴压强估计给出任意小块的四阶矩界。[PositiveSquare](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/PositiveSquare.lean) 和 [PairPolynomial](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/PairPolynomial.lean) 由四点单项式非负，将任意复系数双标签二次和的二阶矩控制归约到两个单分量四阶矩，允许重合格点。对应 `os/contact.md` 式 (1) 的单块步骤。

* [ContactShell](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/ContactShell.lean) 用三维立方壳求和。[ContactTile](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/ContactTile.lean) 核对负坐标分块、中心距离及扩大块体积。[ComplexVariance](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/ComplexVariance.lean) 和 [ContactCorrelation](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/ContactCorrelation.lean) 给出 `readVariance_tiles`，在每块读数二阶矩不超过 $B$ 时，半径 $r$ 的块索引盒内总读数方差不超过 $7200B\cdot26(2r+1)^5$。

* [PairTile](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/PairTile.lean) 按首个格点精确分块。[ContactScale](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/ContactScale.lean) 取 $s\ge16$、$a\le1/s$、块边长 $\lceil 1/(sa)\rceil$。[ContactGap](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/ContactGap.lean) 的 `NearPair.variance` 给出任意空间截断下 $C/s$ 方差界。对固定半径和上界、支撑在 $\|x-y\|_\infty\le1/s$ 的任意双标签联合测试族，`JointConvergence.contact_tendsto` 证明同任意余词的极限协方差趋零，覆盖 `os/contact.md` 式 (1) 和 (2)。

* [PairKernel](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/PairKernel.lean) 和 [PairTrace](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/PairTrace.lean) 将 $H(x)\psi(y-x)$ 的二点读数按位移分解。位移和模长不超过 $8a^3$，故 $\int H=0$ 时极限读数为零。[RadialWindow](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/RadialWindow.lean) 给出与旋转交换的光滑近点截断。[CompactControl](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/CompactControl.lean) 和 [TraceCutoff](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/TraceCutoff.lean) 控制冻结第二变量的误差。[PairRotation](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/PairRotation.lean) 的 `JointConvergence.pair_rotation` 由此给出任意紧支二点测试的近点旋转差趋零，对应 `os/contact.md` 式 (3)，保留接触项。

* [ContactTensor](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/ContactTensor.lean)、[ContactControl](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/ContactControl.lean) 和 [ContactDensity](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/ContactDensity.lean) 先分离词首两点和余词，再用统一衰减权及张量稠密性处理任意联合测试。[ContactPermutation](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/ContactPermutation.lean) 同时置换标签和变量，得到式 (4)。[RemoveContact](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/RemoveContact.lean) 逐对去掉限制。[JointRotation](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/JointRotation.lean) 的 `JointConvergence.rotation_of_separated` 完成按词长归纳。[JointOS](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/JointOS.lean) 的 `JointConvergence.os_of_separated` 给出题面联合 OS，`exists_joint_os_subseq_of_separated` 组合任意网格上的非退化联合抽取。`JointQFT` 将角带归纳导出的分离正旋转接到该入口。

## 分离旋转

* [InsertionInput](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/InsertionInput.lean) 的 `JointSeparatedBound` 与 `JointInsertionChainBound` 固定自有稿 `os/angular.md` 式 (2) 至 (5) 在同一极限场律上的共同估计。双荷源、分离旋转、联合重构和共同真空分别由 `Charge/`、`Rotation/`、`Reconstruction/` 和 `Vacuum/` 维护。定位与有限核论证见 `os/needle.md` 和 `os/contraction.md`，提交 `cd06bb9`。

* [ReverseFejer](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/ReverseFejer.lean) 在半径 $1/(3n)$ 的低频盒内对 $[0,n)^3$ 的傅里叶和取实部下界，得到 $F(1/n)\le54 X_n$。[Sliding](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Sliding.lean) 的 `sliding_of_reflection` 在同一反射正性、内部对称和二点非负的态上给出全部 $m\ge n\ge1$ 的 $X_m/m^2\le C X_n/n^2$。

* [SpinTransfer](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/SpinTransfer.lean) 和 [SpinPath](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/SpinPath.lean) 复用 `Normal.pair_diff_le` 与 `exists_good_path`，对归一化单分量的反射配对求差。[ShiftedBox](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/ShiftedBox.lean) 对任意远移的半径 $p$ 盒给出 $8X_{2p}$ 行和界。[PointDecay](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/PointDecay.lean) 的 `spinTwoPoint_decay` 以 $p=\lfloor l/10^6\rfloor$ 在 $\lfloor l/8\rfloor$ 强归纳，得到任意 $|x|_\infty\ge l\ge1$ 时 $g(x)\le C X_l/l^3$，对应 t1jj 自有稿 `os/envelope.md` 式 (1) 和 (2)，提交 `6ac365e`。

* [GridDecay](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/GridDecay.lean) 的 `grid_spinTwoPoint` 对任意正格距给出 $C(r^{-3}+r^{-1})a^6$ 的异点上界。[WindowCovariance](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/WindowCovariance.lean) 的 `windowPair_le` 取有限截断与网格两重极限，在同一极限场律上给出间隔至少 $r>0$ 的任意两个非负实 Schwartz 窗的二点上界，保留两个窗的质量因子。对应 `os/angular.md` 式 (4) 的涂抹形式，未对对角质量作假设。

* [ChainWeight](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/ChainWeight.lean) 将异槽有序对分为链内、交叉与端点三部分。[InsertionRow](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/InsertionRow.lean) 复用固定版的 `insertionRow_gap_le_dist` 和 `insertion_row_sum_add_one_le`。[InsertionChain](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/InsertionChain.lean) 的 `JointChargeMoments.insertion` 在上述格点和极限输入下，从 `os/angular.md` 式 (2) 同时推出 `JointSeparatedBound` 和 `JointInsertionChainBound`，常数对所有词长和标签共用。

* [ChargeTransfer](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/ChargeTransfer.lean) 将 `FiniteSourceEstimate` 经周期投影与弱极限传至格点，允许任意重合。[ChargeLimit](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/ChargeLimit.lean) 的 `insertion_of_periodic` 再取共同有限截断与既有联合矩极限，直接得到两个插入估计，无需重抽。有限图的混合矩压轴按 t1jj 已确认的逐轴版，每次固定一对分量展开正负荷，保留其余实标签。

* [ChargeAxis](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/ChargeAxis.lean) 和 [ChargeTerm](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/ChargeTerm.lean) 在两个角荷及其他实坐标上分别用独立旋转与符号翻转证明单项式积分非负，对应自有稿 `os/angular.md` 逐轴版 `77ebd43`。[ChargeSeries](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/ChargeSeries.lean) 和 [ChargeTaylor](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/ChargeTaylor.lean) 通过支配收敛逐标号取一次项。[ChargeEnergy](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/ChargeEnergy.lean) 将正系数边展开接回周期 Gibbs 权，`AngularCharge.torus_prod_le_exp` 给出复数自然偏序下的取项界。

* [ChargeCompare](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/ChargeCompare.lean) 和 [ChargeMerge](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/ChargeMerge.lean) 的 `AngularCharge.torus_mixed_le_axis` 将任意实系数、任意标签逐轴压到给定第一轴。[ChargeCross](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/ChargeCross.lean) 和 [ChargeEstimate](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/ChargeEstimate.lean) 的 `Charge.HasPairBound.finiteSourceEstimate` 由单对异轴的双非负源 (3) 得到 (2) 的有限图版本，分派的正负交叉项只用异槽有序对。双荷源 (3) 由 `Charge.torus_pair_bound` 提供。

* [JointRadon](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/JointRadon.lean) 的 `JointConvergence.exists_jointMeasure` 在所有紧支测试上给出同一标签词的正则测度，保留对角质量。[JointCell](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/JointCell.lean) 以每槽格点单点源和 $a^{-3}$ 权重直接给出异槽格点质量 $C_{n,r}a^{3n}$。[JointRegion](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/JointRegion.lean) 和 [JointDensity](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/JointDensity.lean) 沿原始公共滤子取极限。`JointConvergence.exists_separatedDensity` 复用固定版多重黎曼和与 Radon–Nikodym 接口，所得 `Rotation.Represents M K` 同时覆盖所有混合标签且分离区域本质有界。

* [GapOrder](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/GapOrder.lean) 按单个坐标重排整词。[GapBound](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/GapBound.lean) 的 `JointChargeMoments.gap_of_limit` 按 `os/time.md` 式 (2) 同时控制全部实点词，常数与词长、标签、空间位置无关。[ChargeInput](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/ChargeInput.lean) 从同一周期聚点及双荷源取得单项式非负、实压强和异槽源界。[MeshLimit](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/MeshLimit.lean) 的 `ReflectedSpinInput.arbitrary_mesh` 在固定态、固定正单位和格点场下，给任意网格的共同严格子列，保留实窗非退化、混合矩、反射、分离密度和全部插入界。这里的 `ReflectedSpinInput` 是解答内的中间命题。

* [Vacuum/Density](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Vacuum/Density.lean) 已将联合正性化至带标签乘积词，[Vacuum/Multiplet](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Vacuum/Multiplet.lean) 从乘积正性、乘积聚簇及其他 Wightman 字段组装同一真空表示和题面多重场。[Reconstruction/ComplexTime](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Reconstruction/ComplexTime.lean) 建立共同反射空间上的复时间半群，[Rotation/Mirrors](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Rotation/Mirrors.lean) 由同一联合极限取三种法向的反射空间。

* [MeshReconstruction](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/MeshReconstruction.lean) 的 `JointMeshLimit.mirrors` 用同一矩族给出坐标和正负斜面反射空间。`JointMeshLimit.reconstruct` 在有序图连续密度和逐阶角带条件下，从实点词、自伴插入、时间截断、接触推广到联合 Wick 和 Wightman，保持原网格、场律和全部混合矩。`ReflectedSpinInput.qft_of_reconstruction` 用同一归一化将任意网格分支与记录尺度上的全分量非零二点分支合并。

## 切面

* [CutCharge](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/CutCharge.lean) 在两枚正荷、两枚负荷上逐槽取项。[CutLimit](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/CutLimit.lean) 保留两个独立负权，优化后消去正则化参数，并将 $N^2$ 倍的四点实部界沿周期弱极限传递。[CutRotation](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/CutRotation.lean) 和 [CutCross](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/CutCross.lean) 经共同 $\pi/4$ 旋转和坐标交换，将两个交叉矩之差的绝对值控制在四点荷实部的四分之一内。对应自有稿 `continuity/cut.md` 式 (6) 至 (8) 的四点输入，提交 `8fa400d`。

* [CutWard](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/CutWard.lean) 直接复用 `Infrared.gibbs_variation` 在无限格 Gibbs 态上以区域指示函数为角速度，得到切面电流等式。[CutBound](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/CutBound.lean) 给出式 (7) 和 (8) 的单步估计。[CutCount](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/CutCount.lean) 对连续半径的跨边分别按起点和终点计数，每点至多六次。[CutDecay](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/CutDecay.lean) 给出严格收缩时的几何衰减和可和性，以及反向推论 `Cut.Bound.linear`，二点不可和时对所有 $R$ 有 $X_R\ge NR/(12 e^2\beta)$。

* [BulkPressure](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/BulkPressure.lean) 复用任意两个 Gibbs 窗的密度比较和已有平铺，由可和参考态的单轴压强上界得同温一切平移不变态磁化为零。[CutThreshold](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/CutThreshold.lean) 在单对荷源可用的每个有序温度选取周期聚点，沿有序温度列逼近题面下确界。若该点的各向同性平移态唯一，`Cut.critical_linear` 得到上述显式线性下界。`Cut.critical_not_summable` 只在磁化为零的分支用各向同性唯一性。对应 `os/vector/fixed.md` 式 (2) 和 `continuity/boundary.md`。

## 下侧极限

* [MixingLimit](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/MixingLimit.lean) 复用相图端的 `cylinder_correlation_bound` 和 `exists_cylinder_L2`，在弱极限上传递全部实平方可积函数的平移混合、立方对称、坐标及斜面反射正性。`ae_constant_of_reflected_limit` 对任意单个非零格移适用，尤其包括两步格移。
* [LowerLimit](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/LowerLimit.lean) 的 `exists_lowerLimit` 从严格下侧取同一临界平移不变、内部不变 Gibbs 态。`ZeroPhase` 只陈述零自发磁化时不变扇区的唯一性及其代表在全体 Gibbs 态中的纯性。[LowerCharge](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/LowerCharge.lean) 的 `IsLowerLimit.growth` 从 `ZeroPhase` 和单对周期荷源界得所选聚点二点不可和及显式线性下界。`IsLowerLimit.input` 另需该聚点纯。此处未假定临界磁化为零。

* `4c2c3d2` 中最后两层的单侧更新还会读到第三层。采用 `aba5d12` 的 `continuity/tail.md` 修订论证先在两副本得到相邻两层交换，再用指数核稠密性向外增加两层，直至任意有限窗。最后对两种相对位移的尾配对使用交换。[Tail/Layer/Exchange](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Tail/Layer/Exchange.lean) 通过双份周期比较给出相邻层交换，[Tail/Removal/Reflection](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Tail/Removal/Reflection.lean) 复用 `StatisticalMechanics.eq_of_two_layers`，[Tail/Joining/Purity](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Tail/Joining/Purity.lean) 以两份尾条件配对给出 `IsLowerLimit.pure_of_exchange`。

## 隐藏坐标

* [DominatedPhase](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/DominatedPhase.lean) 的 `pure_of_dominated` 把纯性归结为受有限倍控制的 Gibbs 分量等于原态。`zeroPhase_of_projection` 将 [Activation/Stability](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Activation/Stability.lean) 的仿射激活压强接口与投影同律后的恢复接到 `ZeroPhase` 所需的两个结论，不假定分量平移不变。
* 依据 `060043e` 的 `continuity/resample.md` 式 (1)、(5)，[Amplitude/Response](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Amplitude/Response.lean) 复用固定版 `FiniteSpin.abs_expectation_le_of_abs_coupling_le`、对数配分导数和连续振幅 FKG。[Amplitude/Bond](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Amplitude/Bond.lean) 将带符号外界放入逐键耦合。[Amplitude/Profile](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Amplitude/Profile.lean) 和 [Amplitude/Change](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Amplitude/Change.lean) 分别证明格条件、第一轴对齐外界和第二轴删去外部耦合的配分增量比较。

* [Amplitude/Local](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Amplitude/Local.lean) 和 [Amplitude/Aligned](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Amplitude/Aligned.lean) 对外部符号求和，得到固定外部振幅下两色密度的比较。[Amplitude/Split](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Amplitude/Split.lean) 和 [Amplitude/Volume](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Amplitude/Volume.lean) 分解有限乘积先验，得 `mean_volume` 和 `aligned_antitone`。任意嵌套区域和连续递增读数均可用，允许任意非负半径。

* [Amplitude/Ratio](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Amplitude/Ratio.lean)、[Amplitude/Variation](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Amplitude/Variation.lean) 与 [Amplitude/Boundary](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Amplitude/Boundary.lean) 在原振幅处重加权，指数比只读内盒及一层外邻。[Amplitude/Error](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Amplitude/Error.lean) 的 `compare_base` 以同一原振幅下的两份磁化控制误差。[Amplitude/Signs](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Amplitude/Signs.lean) 通过归一化消去投影能量，识别真实和自由符号概率，接入 [Replacement/LocalError](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Replacement/LocalError.lean)。

* [Amplitude/Direction](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Amplitude/Direction.lean) 复用平面场的两符号平均。[Amplitude/Coordinate](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Amplitude/Coordinate.lean)、[Amplitude/Sample](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Amplitude/Sample.lean) 和 [Amplitude/Factor](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Amplitude/Factor.lean) 按投影和圆周分解原 Gibbs 更新。观察实际分量平方 $q_x=\rho_x^2t_x$ 以保证零半径处连续，见 `e3ced59`。
* [Amplitude/Magnetic](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Amplitude/Magnetic.lean) 给出两轴正边界磁化误差在受控 Gibbs 分量下均值趋零。[Amplitude/Prediction](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Amplitude/Prediction.lean)、[Amplitude/Update](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Amplitude/Update.lean) 和 [Amplitude/Domination](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Amplitude/Domination.lean) 给出式 (5) 的 `Amplitude.dominated`，对任意非负连续投影权、任意有限区域、取值于 $[0,1]$ 的连续递增平方读数成立。接续采用 `b9b2b44` 的一阶量平移平均。

* [Activation/Unique](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Activation/Unique.lean) 已从带仿射权协方差、横向正性及零自发磁化推出平移不变态及受有限倍控制分量的投影同律。
* [Amplitude/Saturation](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Amplitude/Saturation.lean) 定义单点读数取等。[Amplitude/Kernel](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Amplitude/Kernel.lean) 与 [Amplitude/Conditional](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Amplitude/Conditional.lean) 在原规格中固定有限投影后更新圆周方向，`integral_regenerate` 给出保持 Gibbs 期望的等式。[Amplitude/Law](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Amplitude/Law.lean) 和 [Amplitude/Readout](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Amplitude/Readout.lean) 给出全自旋空间上的有限对齐律，保持原投影，逐点平方均值恰等于对齐预测的均值。

* [Amplitude/Infimum](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Amplitude/Infimum.lean) 取所有包含读数位置的有限区域上的对齐均值下确界。[Amplitude/Cluster](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Amplitude/Cluster.lean) 用圆周更新的平移、嵌套和表面界，选得所有平移均满足约束的聚点。[Amplitude/Stationary](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Amplitude/Stationary.lean) 将该聚点接到 [平移平均](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Amplitude/Average/Stationary.lean)，由横轴交换给单点下界取等，再用 [联合律恢复](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Amplitude/Recovery/Equal.lean) 给出投影同律的受控 Gibbs 分量等于原态。
* [ZeroPhase](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/ZeroPhase.lean) 中 `stationary_eq_of_zero` 和 `stationary_pure_of_zero` 对 $N\ge3$、正逆温度下自发磁化为零的情形同时给出平移不变态唯一性及全 Gibbs 极端性。结合 [Tail/Joining/Pure](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Tail/Joining/Pure.lean) 的 `IsLowerLimit.pure`，得到题面临界点的同一纯态。

## 证明衔接

* 相图可直接导入 `ONModel3D.QuantumFieldTheory.SpinField.Critical.ZeroPhase`。命名空间为 `QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical`。调用 `stationary_eq_of_zero` 与 `stationary_pure_of_zero` 均需 $N\ge3$、$\beta>0$ 和 `spontaneousMagnetization N β = 0`。临界纯性本身不以临界磁化为零为前提。
* 多标签重构沿 `os/time.md` 给出的截断链和时间曲线进行。[Reconstruction/SpinLimit](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Reconstruction/SpinLimit.lean) 已由有序图上的连续密度、时间截断、联合 OS 和同一组场律及混合矩得到 `IsSpinLimit`。[Rotation/Insertion](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Rotation/Insertion.lean) 从共同点词、插入和时间间隔估计构造同一批自伴算子及时间截断。[Rotation/ChartDensity](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Rotation/ChartDensity.lean) 已从同一分离密度和反射空间给出连续有序密度。[Rotation/AngleExtension](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Rotation/AngleExtension.lean) 已给出向量值 Hankel 曲线的带延拓，[Rotation/AngularStep](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Rotation/AngularStep.lean) 已闭合角带归纳。
* 一般 $N\ge3$ 的投影唯一与受控分解依据 `os/vector/activate.md` 以及 `continuity/resample.md` 的 `fd05cba`、`060043e`、`e3ced59` 与 `b9b2b44`。平移平均只保留投影律、表面比较与逐点平方下界。临界纯性采用 `aba5d12` 的 `continuity/tail.md`。
* `SeparatedRotations` 只要求避开所有碰撞面的紧支测试。多标签分离旋转依据 `os/angular.md` 的 `f09420b` 与 `e3ced59`。`os/contact.md` 式 (1) 至 (4) 的推广已完成。

## 核验

在同一 Lake 工程用 `lake --packages=.lake/package-overrides.json env lean -j1` 增量检查。工具链为 Lean `v4.37.0-rc1`，固定 Ising `556d5061f6ba8ddf87e684cc077620ae24f5ca06` 和 Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`。

* 只导入 `ONModel3D.QuantumFieldTheory.SpinField.Critical.Result`，将[原题声明](../input/README.md#statement)改写为同型 `example`，直接应用 `exists_nonzero_qft_limit N` 通过。原名定理及 `exists_euclidean_mesh` 均来自 `ONModel3D.QuantumFieldTheory.SpinField.Critical.Result`。两者的公理闭包均只含 `propext`、`Classical.choice`、`Quot.sound`。
* 题面版本 `7122287ec6d9364aca008c66acc907063b113e44`。只读声明工具返回 `fingerprint = 7e5da68404760fee`、`usesStatements = []`、`unregisteredHoles = []`。题面定义与 `5bb162e` 一致。
* 结果导入链含本仓 `Critical` 下 624 个模块。对照正式提交，所有本仓依赖都有已跟踪的源码与本机对象。17 个文件的源码或直接依赖的时间戳比编译对象更晚。逐一执行无产物的原生单文件检查，全部通过，未改写共享对象。
* 核验级别为 `Proof term checked`。未运行 Comparator，未整图重建 OS 依赖。

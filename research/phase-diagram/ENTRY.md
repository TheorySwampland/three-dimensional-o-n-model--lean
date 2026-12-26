# 三维 $O(N)$ 模型的相图与红外极限

[两条目标与数学来源](input/README.md) · [覆盖范围](work/COVERAGE.md) · [证明进度](work/STATE.md) · [临界态](../critical-state/ENTRY.md) · [检索与复用 Ising 定理](../../README.md#reusing-ising-proofs)

## 任务

对任意正整数 $N$，形式化齐次纯相的分类、唯一的有序温区和有序态的红外极限。直接使用[相与磁化](../../ONModel3D/Definition/Phase.lean)和[同一向量场的联合收敛](../../ONModel3D/QuantumFieldTheory/SpinField/Definition.lean)。

相图证明放在 `ONModel3D/StatisticalMechanics/PhaseDiagram/`。红外证明与[横向场定义](../../ONModel3D/QuantumFieldTheory/SpinField/OrderedPhase/Definition.lean)同目录。两个主题共用仓根的 Lake 项目及已有临界态引理。

## 齐次外场选态与响应

本项采用题面版本 `e769ab6dff60597937133870caa45190b661c19d` 的 `QFTModel/ONModel3D/StatisticalMechanics/ExternalField/Challenge.lean`，目标为 `QFTModel.ONModel3D.StatisticalMechanics.ExternalField.selection_and_response`。在 `ONModel3D/Definition/HomogeneousField.lean` 和 `ONModel3D/StatisticalMechanics/ExternalField/Definition.lean` 沿用该版本的定义，只调整本仓的导入路径。证明放在 `ONModel3D/StatisticalMechanics/ExternalField/`，由 `Result.lean` 给出完整结论。

对每个 $N\ge 2$ 构造同一族态。固定正场时，证明平移不变 Gibbs 态唯一、它在全体 Gibbs 态中为纯态、任意有限区域沿包含关系取自由边界极限都得到它，并证横向关联指数衰减。撤场时允许逆温度和方向共同变化，极限是沿指定方向达到最大磁化的唯一平移不变 Gibbs 态，并且是纯态。

复用[周期场态、聚点和变温幂界](../../ONModel3D/StatisticalMechanics/FixedCenter/Large/PowerBound.lean)，补齐固定正场聚点与所选态的认同以及任意方向的结论。指数 $a=1/125$、$b=3/314$ 在选取 $N$ 前给定。对每个 $N$ 和正逆温度紧集 $K$，两式共用一个常数。

数学依据见[正场唯一性与零场支撑面](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/d2f15a3e53cdcba391420671ad2a771ddcdeace4/research/ising-to-o-n/work/continuity/face.md)、[符号替换与纯性](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/d2f15a3e53cdcba391420671ad2a771ddcdeace4/research/ising-to-o-n/work/continuity/resample.md)、[加权旋转式 (2) 与居中局部极限](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/d2f15a3e53cdcba391420671ad2a771ddcdeace4/research/ising-to-o-n/work/ising-ii/positive.md)及[变温极限式 (2)](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/d2f15a3e53cdcba391420671ad2a771ddcdeace4/research/ising-to-o-n/work/continuity/thermal-limit.md)。

完整证明见 [`selection_and_response`](../../ONModel3D/StatisticalMechanics/ExternalField/Result.lean#L78)。[证明路线](work/external-field.md)说明如何用协方差支配和高斯平均统一处理 $N\ge 2$ 的正场唯一性。

## 有限图的 Lee–Yang 无零区

题面版本为 `e769ab6dff60597937133870caa45190b661c19d`，见 `QFTModel/ONModel3D/StatisticalMechanics/LeeYang/Challenge.lean` 的 `QFTModel.ONModel3D.StatisticalMechanics.LeeYang.partition_ne_zero`。在 `ONModel3D/StatisticalMechanics/LeeYang/` 沿用题面的 `Definition.lean`，只调整本仓的导入路径。在 `Partition.lean` 证明原声明。

对 $N\ge 2$，顶点和边分别为任意有限类型，每条边两端不同。轴向取任意单位向量，逐边允许任意实横向算子 $L_b$ 满足 $\lVert L_b\rVert\le J_b$，包括取等。各点的横向二次惩罚为任意正半定算子。横向复场的实部 $p_i$ 任意，虚部 $q_i$ 满足 $\lVert q_i\rVert<\operatorname{Re} h_i$ 时，证明配分函数非零。

数学依据见[球面 Lee–Yang 定理式 (1)](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/d2f15a3e53cdcba391420671ad2a771ddcdeace4/research/ising-to-o-n/work/continuity/cone-source.md#L3-L21)和[波算子闭包](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/d2f15a3e53cdcba391420671ad2a771ddcdeace4/research/ising-to-o-n/work/continuity/cone-heat.md)。可复用 [`Stable.evolve`](../../ONModel3D/StatisticalMechanics/LeeYang/Stable.lean#L37)、[`nonzero_tube`](../../ONModel3D/StatisticalMechanics/LeeYang/Tube.lean#L39) 及 [`Admits.edge` 与 `Admits.pin`](../../ONModel3D/StatisticalMechanics/LeeYang/Interaction.lean#L17-L45)。已有的[协方差界](../../ONModel3D/StatisticalMechanics/LeeYang/Result.lean#L25)另列。

完整证明见 [`partition_ne_zero`](../../ONModel3D/StatisticalMechanics/LeeYang/Partition.lean#L119) 和[证明路线](work/lee-yang.md)。

## 零场刚度与横向振幅

题面版本为 `e769ab6dff60597937133870caa45190b661c19d`，目标为 `QFTModel/ONModel3D/StatisticalMechanics/Stiffness/Challenge.lean` 中的 `QFTModel.ONModel3D.StatisticalMechanics.Stiffness.stiffness_law`。将题面的 `Definition/SpinSpectrum.lean` 和 `StatisticalMechanics/Stiffness/Definition.lean` 放在本仓 `ONModel3D/` 的对应位置，只调整导入路径。证明放在 `ONModel3D/StatisticalMechanics/Stiffness/`，由 `Result.lean` 给出原声明。

对每个 $N\ge 2$，证明刚度 $\rho$ 在所有 $\beta>0$ 处连续、非负，且 $\rho>0\iff m_*>0$。在有序区，横向振幅 $A$ 为正且连续，满足 $\rho A=m_*^2$。每个方向都有对应的平移遍历 Gibbs 态。对每个平移遍历 Gibbs 态证明键中点的扭转响应公式，有序时还要在同一态上计算自旋谱，保留任意方向的低动量极限。零磁化时仍需证明扭转响应消失。XY 另要求自由态的响应给出同一刚度，并证明 $\rho>0\iff\beta>\beta_c$。

* 有序相见[刚度张量](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/d2f15a3e53cdcba391420671ad2a771ddcdeace4/research/ising-to-o-n/work/continuity/stiffness.md#L3-L27)、[自旋与角流](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/d2f15a3e53cdcba391420671ad2a771ddcdeace4/research/ising-to-o-n/work/continuity/crossover.md#L3-L33)和[变温极限](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/d2f15a3e53cdcba391420671ad2a771ddcdeace4/research/ising-to-o-n/work/continuity/thermal-limit.md#L3-L15)。
* 零磁化及 XY 见[弱偏移的二次系数](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/d2f15a3e53cdcba391420671ad2a771ddcdeace4/research/ising-to-o-n/work/continuity/pressure-reverse.md#L26-L34)、[剩余刚度消失，含三分量情形](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/d2f15a3e53cdcba391420671ad2a771ddcdeace4/research/ising-to-o-n/work/uniform-phase-diagram/ordering/stiffness.md#L3-L21)和 [XY 刚度起点](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/d2f15a3e53cdcba391420671ad2a771ddcdeace4/research/ising-to-o-n/work/continuity/onset.md#L3-L13)。
* 可复用[相分类](../../ONModel3D/StatisticalMechanics/PhaseDiagram/ScalarDiagram.lean#L34-L50)、[平面模型相图](../../ONModel3D/StatisticalMechanics/PhaseDiagram/PlanarDiagram.lean#L36-L45)、[横向场极限](../../ONModel3D/QuantumFieldTheory/SpinField/OrderedPhase/Goldstone.lean#L40)和[外场选态](../../ONModel3D/StatisticalMechanics/ExternalField/Result.lean#L78)。

## 磁化率阈值处的二点衰减

本轮接[相图矩阵的两条二点结论](https://github.com/ACACIA0047/constructive-qft-comparator/blob/8c7b02edad8c19554a8edb7dd3d7979a0dd665bb/topic/lattice-spin/phase-diagram.zh.md#L68-L69)。主要落点为 `ONModel3D/StatisticalMechanics/PhaseDiagram/Decay/`，由 `Result.lean` 汇总。沿用 [Threshold.betaStar](../../ONModel3D/StatisticalMechanics/PhaseDiagram/Threshold/Definition.lean)、[isotropicState](../../ONModel3D/StatisticalMechanics/PhaseDiagram/IsotropicLimit.lean) 和 [spinTwoPoint](../../ONModel3D/StatisticalMechanics/PhaseDiagram/TwoPoint.lean)。先取热力学极限。记 $\pi_N=\mathrm{isotropicState}(N,\beta_*(N))$，$G_\nu(x)=\mathbb E_\nu[s_0\cdot s_x]$。研究稿用 $z=s^1+\mathrm i s^2$，各向同性时 $\mathbb E_\nu[z_0\overline{z_x}]=(2/N)G_\nu(x)$。

1. **全部向量模型。** 对每个 $N\ge2$、每根空间坐标轴 $i$，沿所有正整数 $R\to\infty$ 有 $R G_{\pi_N}(R e_i)\to0$。取 [state_at_star](../../ONModel3D/StatisticalMechanics/PhaseDiagram/Threshold/Result.lean#L82-L94)。二分量直接复用 [Stiffness.axial_decay](../../ONModel3D/StatisticalMechanics/Stiffness/Planar/Growth.lean#L85-L99)。其余按[红外尺度消失](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/4730c9da867f2fa579a5f2f355c0e5ea5bbbfadd/research/ising-to-o-n/work/non-gaussianity/summable/vanish.md#L3-L16)。
2. **严格幂次。** 对每个 $2\le N\le4$，存在 $\epsilon_N>0$、$C_N>0$，使得对所有正整数 $R$ 和每根轴 $i$，$G_{\pi_N}(R e_i)\le C_N R^{-1-\epsilon_N}$，并且[盒和](../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Susceptibility.lean#L22-L23)至多为 $C_N R^{2-\epsilon_N}$。三、四分量按[严格幂次](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/4730c9da867f2fa579a5f2f355c0e5ea5bbbfadd/research/ising-to-o-n/work/non-gaussianity/summable/strict.md#L3-L14)及实际引用。证明不能外加快纪录有无穷多次的假设。
3. **XY 全温段。** 沿用 [XY.freeState](../../ONModel3D/StatisticalMechanics/PhaseDiagram/XY/Free.lean#L70)。按[磁化起点处的证明](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/d12c2c922c69cd7eb417db030a7c819adec35f19/research/phase-diagram/work/xy/endpoint.md#L3-L14)取一对 $\epsilon,C>0$，对全部 $0<\beta\le\mathrm{criticalBeta}(2)$ 及所有 $x\in\mathbb Z^3$，有 $G_{\rm free,\beta}(x)\le C(1+\|x\|_\infty)^{-1-\epsilon}$。复用 [planar_threshold](../../ONModel3D/StatisticalMechanics/PhaseDiagram/Threshold/Result.lean) 对接前两项。可优先独立推进此项。

按[研究交接](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/4730c9da867f2fa579a5f2f355c0e5ea5bbbfadd/research/ising-to-o-n/work/non-gaussianity/HANDOFF.md#L9-L22)区分 $\beta_*$ 和 $\beta_c$。不要求证明阈值重合、临界指数存在或三分量以上的非高斯性。逐项按完整量词、实际声明来源和标准公理核验，保留原有定理。

## 磁化率发散集合上的估计

前两条[后续题面](https://github.com/ACACIA0047/constructive-qft-comparator/blob/d7900fd1958b3d4e070c0109214d3c14e6edbad5/QFTModel/ONModel3D/StatisticalMechanics/Susceptibility/Challenge.lean)与上面的严格幂次分开验收。原有任务顺序不变。四条均取 $N\ge2$，覆盖磁化率发散的全部正逆温度，不要求发散集合连通。[输入与归一化](input/README.md#divergent-susceptibility)固定了题源。主要落点为 `ONModel3D/StatisticalMechanics/Susceptibility/`。

1. `axial_product_lower_bound`。在任意平移不变 Gibbs 态的全点积二点函数不可和时，证明所有充分大的整数半径满足 $R G(R e_i)X_R\ge c\log R$，三条轴共用常数。
2. `pressure_energy_summability`。先取无限时间，再放大周期截面，给出化学势增压 $g$ 与其凸共轭 $e$。在正逆温度紧集内，发散集合上两列非负项的全部部分和共用一个上界。先核对有限图定义和既有归一化。
3. `field_stiffness_lower_bound`。在[新版本](https://github.com/ACACIA0047/constructive-qft-comparator/blob/fd7c94095bdfe7dd17932d291e017d3c8d2db0ed/QFTModel/ONModel3D/StatisticalMechanics/Susceptibility/Challenge.lean)上接正场刚度。$N\ge3$ 时取 $0<h\le1$，在每个正逆温度紧集与发散集合的交上统一证明 $\rho(h)\ge c\sqrt h$。$N=2$ 时取 $\gamma<1/2$，在整个发散集合用同一 $c,\gamma,h_0>0$ 证明 $0<h\le h_0$ 时 $\rho(h)\ge ch^\gamma$。使用正场平移不变 Gibbs 态和横向空间二阶矩。
4. `pressure_energy_powers`。采用[对数修正版](https://github.com/ACACIA0047/constructive-qft-comparator/blob/54bf7118cb76c07767a9ada456e698078f1c3ab7/QFTModel/ONModel3D/StatisticalMechanics/Susceptibility/Challenge.lean#L46-L57)。对 $N\ge2$，在每个正逆温度紧集与发散集合的交上统一给出 $g(\mu)\ge c|\mu|^3/\log^2(1/|\mu|)$ 和 $e(v)\le C|v|^{3/2}\log(1/|v|)$，包括统一的小参数半径。

接完四项后，先做[临界自由盒的四平面特例](../critical-state/ENTRY.md#四张正交平面)，再沿用长柱、表面压强、外场转角与横向首质量的顺序。

## 有序长柱的横向振子谱

[独立题面](https://github.com/ACACIA0047/constructive-qft-comparator/blob/a3f09eb772adb682d96ac4463ac87a7f48166b0d/QFTModel/ONModel3D/StatisticalMechanics/Cylinder/Challenge.lean) `Cylinder.oscillator_spectrum`，版本 `a3f09eb7`。按[题源和计数约定](input/README.md#ordered-cylinder)取固定 $N\ge2$、固定正逆温度和 $m_*>0$。先取无穷柱长，再沿全部偶宽 $L$ 放大周期正方形截面。每个表示、动量和窗口共用同一真空归一化和体刚度。主要落点为 `ONModel3D/StatisticalMechanics/Cylinder/`。排在发散集合的估计之后，不改变在途任务。

按内部次数 $n(R)\le D\sqrt L$ 及全部横动量一致验收热迹与整数重数，并验收任意有界 $LE$ 窗口的覆盖。$4\pi$ 附近是不变子空间的首个正能量簇，总重数十、零动量二。计数按固定小窗口，允许有限宽度时分裂。无需逐能级温度导数。

## 可和温度与非零场的全体 Gibbs 态唯一性

长柱之后优先取[五条题面](https://github.com/ACACIA0047/constructive-qft-comparator/blob/d339d4e9c2e1c760d0edf9ef44540a934ce3d19d/QFTModel/ONModel3D/StatisticalMechanics/Susceptibility/ShortArm/Challenge.lean)（`d339d4e9`）。主要落点为 `ONModel3D/StatisticalMechanics/Susceptibility/ShortArm/`。按[输入及原型](input/README.md#boundary-screening)分项验收。以下各取 $N\ge2$。

* 零场。先接 `summable_iff_exponential` 与 `unique_of_summable`。在可和集的任意正紧子集上，任意单位轴、任意外自旋共用一对指数常数。单臂须穿出大盒。比较**所有** Gibbs 态，固定窗收敛对确定外自旋一致。`interior_comparison` 再给两份任意外界混合的整个内盒全变差与相对熵。允许按原稿的内盒路线直接得到唯一性。
* 非零场。`unique_in_field` 使用旧齐次场规格，比较全体场 Gibbs 态。`profile_screening` 另给有共同空轴和正分量的有界场表，在固定内盒比例下控制全变差和所选空轴的单臂。保留撤场时的尺度损失。

不要求发散集连通。零场结论不覆盖 $\beta_*$、$\beta_c$，不反推唯一性蕴含磁化率可和。

同组定量加强接在上述五条之后。[`Rate.transverse_mass_rates`](https://github.com/ACACIA0047/constructive-qft-comparator/blob/29b2869f13a55b8b1154b67e27fbde42ad469e25/QFTModel/ONModel3D/StatisticalMechanics/Susceptibility/ShortArm/Rate/Challenge.lean)（`29b2869f`）放在 `ShortArm/Rate/`。零场须可和，固定齐次非零场允许任意正温度。全自旋窗口用两份外自旋的最坏全变差，内壁和轴点逐份一致，出盒只取上确界。

[`Uniform.linear_screening_rate`](https://github.com/ACACIA0047/constructive-qft-comparator/blob/e30a5ddb5e6558eef555d049cebe60544cd6c137/QFTModel/ONModel3D/StatisticalMechanics/Susceptibility/ShortArm/Uniform/Challenge.lean)（`e30a5ddb`）在本组同一场表上给出更短的尺度。独立验收，落点 `ShortArm/Uniform/`。$0<h\le1$ 且 $R\ge D h^{-1}\log(2/h)$ 时，两项共同上界为 $C e^{-chR}$。只约束盒内场。此版本可共用 `profile_screening` 的实际开边和窗口构造，须保留原全部半径命题。

## 一个表面压强判别两个阈值

接在可和温度与非零场的全体 Gibbs 态唯一性之后，目标是 [Susceptibility.Surface.surface_thresholds](https://github.com/ACACIA0047/constructive-qft-comparator/blob/809e95331ec1352a05bf1137904b60798c26712f/QFTModel/ONModel3D/StatisticalMechanics/Susceptibility/Surface/Challenge.lean)，版本 `809e9533`，指纹 `1eb03aa7439ab31c`。主要落点为 `ONModel3D/StatisticalMechanics/Susceptibility/Surface/`。沿用[已有输入与题源](input/README.md#surface-pressure)。不改变在途任务。

取 $N\ge2$ 及一切 $\beta>0$。先固定源强取全部偶周期边长的极限。两道接缝只除一次 $L^2$，两半的 $X+\mathrm iY$、$X-\mathrm iY$ 都乘同一个复参数。表面压强、两组按面积计数的零点极限和体刚度在同一份结论中选取。分别识别磁化率发散集合与有序集合，不预设两阈值重合或有序集连通。

## 外场转角与压强曲率

接在表面压强题之后。版本 `cf480638`，[两条题面](https://github.com/ACACIA0047/constructive-qft-comparator/blob/cf480638464ffd93f5c22498c4d31e50dcbefb73/QFTModel/ONModel3D/StatisticalMechanics/Susceptibility/Rotation/Challenge.lean)与[输入](input/README.md#field-rotation)，主要落点 `ONModel3D/StatisticalMechanics/Susceptibility/Rotation/`。不改变在途任务。

1. `finite_angle_bounds` 对所有 $N\ge2$ 的有限铁磁图取任意实角表，允许一处多个场项以及任意垂直于所选平面的实背景场。实角、虚角的四个界都要使用原图对齐后的同一横向核。
2. `pressure_curvature` 对每个 $\beta,h>0$，沿 $i$ 施场、在 $i,j$ 平面引入化学势。先送时间长度到无穷，再送偶横宽到无穷。全部 $\mu$ 共用同一正场自由极限和同一压强函数。曲率在固定正场处读取，不取撤场极限。

同组随后接[有序紧区间的两条题面](https://github.com/ACACIA0047/constructive-qft-comparator/blob/e30a5ddb5e6558eef555d049cebe60544cd6c137/QFTModel/ONModel3D/StatisticalMechanics/Susceptibility/Rotation/Ordered/Challenge.lean)，版本 `e30a5ddb`，主目录 `Rotation/Ordered/`。`ordered_response` 覆盖每个 $N\ge2$，含 $N\ge3$ 的严格三次下界。`planar_expansion` 只取 XY，保留 $|\mu|\le K\sqrt h$ 整条带和 $h=0+$ 右导数。沿用[本组外场和旋转约定](input/README.md#field-rotation)，联合增压统一减去零场零偏移值。

## 选向后的弱场极限

作为有序响应的延伸，按[题源与验收范围](input/README.md#ordered-weak-field)分别接入 `Susceptibility/Rotation/Ordered/`。先保留现有批次及优先顺序。版本 `bd8b8ada`，共用[零场实测刚度](https://github.com/ACACIA0047/constructive-qft-comparator/blob/bd8b8ada0d6590bb9c16ade36fe127a632c2a127/QFTModel/ONModel3D/StatisticalMechanics/Susceptibility/Rotation/Ordered/Definition/Measurement.lean)。固定任意已知有序点，无需排除重入。

* [`Entropy.entropy_split`](https://github.com/ACACIA0047/constructive-qft-comparator/blob/bd8b8ada0d6590bb9c16ade36fe127a632c2a127/QFTModel/ONModel3D/StatisticalMechanics/Susceptibility/Rotation/Ordered/Entropy/Challenge.lean)。$N\ge2$，先沿偶边长周期立方盒取体极限，后降场。保留 $N=2$ 退化记录及 $a=0$ 的两项熵，条件磁化只取 $0<a\le1$。
* [`Yukawa.transverse_yukawa`](https://github.com/ACACIA0047/constructive-qft-comparator/blob/bd8b8ada0d6590bb9c16ade36fe127a632c2a127/QFTModel/ONModel3D/StatisticalMechanics/Susceptibility/Rotation/Ordered/Yukawa/Challenge.lean)。$N\ge3$，外场在转角平面中，读数垂直于该平面。先时间后偶横宽。由同一实场导数归一，验收任意方向三维动量与带权端点弱极限。

## 有序增压与有限截面

现有批次顺序不变，以下是 [`06c8cc31` 的补充输入](input/README.md#pressure-and-harmonics)，按原型独立验收。前两项用有序响应组的 `Ordered.Measured`。第三项复用长柱组的内部正交作用，不需要有序点。

* [`Cubic.cubic_lower_bounds`](https://github.com/ACACIA0047/constructive-qft-comparator/blob/06c8cc316e0415b4d5cf0b0326167c51d7567a8e/QFTModel/ONModel3D/StatisticalMechanics/Susceptibility/Rotation/Ordered/Cubic/Challenge.lean)，$N\ge3$。同一体刚度、压强及凸共轭，保留三项显式单侧界。主落点 `Susceptibility/Rotation/Ordered/Cubic/`。
* [`Profile.periodic_pressure`](https://github.com/ACACIA0047/constructive-qft-comparator/blob/06c8cc316e0415b4d5cf0b0326167c51d7567a8e/QFTModel/ONModel3D/StatisticalMechanics/Susceptibility/Rotation/Ordered/Profile/Challenge.lean)，$N\ge2$。两种正源有共同物理周期。先沿边长为 $2L$ 倍数的周期盒取体极限，再细化格距。验收非线性变分值和源参数的各固定阶导数。主落点 `Susceptibility/Rotation/Ordered/Profile/`。
* [`Harmonic.leading_multiplets`](https://github.com/ACACIA0047/constructive-qft-comparator/blob/06c8cc316e0415b4d5cf0b0326167c51d7567a8e/QFTModel/ONModel3D/StatisticalMechanics/Cylinder/Harmonic/Challenge.lean)，$N\ge2$，主落点 `Cylinder/Harmonic/`。单独使用非空有限连通截面，层内各存在的边、层间各键均为正。在对称转移中用真空线，对应可逆转移的常数线。$N\ge5$ 偶部仍须去掉所有内部不变函数。

## 横向平面谱的最低质量

接在外场转角与压强曲率之后，按[原型](https://github.com/ACACIA0047/constructive-qft-comparator/blob/3561813e34250b074e60cadf05342e51b4fe8740/QFTModel/ONModel3D/StatisticalMechanics/ExternalField/Pole/Challenge.lean#L13-L17)与[输入](input/README.md#transverse-pole)实现 `ExternalField.Pole.transverse_pole`，主要落点为 `ONModel3D/StatisticalMechanics/ExternalField/Pole/`。固定版本 `3561813e`，指纹 `fbce30f6700e6825`。

每个 $N\ge2$ 在正逆温度紧区间与 $0<h\le1$ 上给未归一化平面和的首质量原子一致下界。仅在有序集内的紧区间加上撤场平方根渐近。两句用同一个衰减率、同一个选态族，零场系数复用刚度定律。无需排除重入或假设原子孤立。

## 横向质量与增压端点

排在横向平面谱之后，前序工作不变。按 [`f3f726e6`](https://github.com/ACACIA0047/constructive-qft-comparator/blob/f3f726e607faf0739fc4a1b02b0852fa699cac6a/QFTModel/ONModel3D/StatisticalMechanics/Susceptibility/Edge/Challenge.lean) 与[输入](input/README.md#mass-and-charge)分项验收。主要落点 `ONModel3D/StatisticalMechanics/Susceptibility/Edge/`。复用既有轴向二点、正场选态和周期柱压强。

1. `transverse_mass_response`，$N\ge2$。任意正场下比较 $\log\tanh(\tau/4)$，取常数一。穿过零场的局部 Lipschitz 结论限磁化率有限点。
2. `pressure_at_mass_edge`，$N\ge2$。实场垂直于化学势平面，XY 只能取零实场。质量按同一系统的二点函数测量。区分正紧温区的一致下界与固定正质量点的邻域估计。
3. `xy_charge_energy`，仅 $N=2$，零实场。对所有正逆温、全部实密度及化学势给严格凸性和连续可微性。两个定量模量在紧区间上一致。

## 投影单项矩与弱键衰减

接在横向质量与增压端点之后，固定题面 `fb55ce0a`。按[输入](input/README.md#projection-and-bond-strength)分别验收。主要目录相对 `ONModel3D/StatisticalMechanics/`。

1. [`ProjectedMoment.moment_comparison_iff`](https://github.com/ACACIA0047/constructive-qft-comparator/blob/fb55ce0a98a6d5dd5cb190909eeb77250294f1ad/QFTModel/ONModel3D/StatisticalMechanics/ProjectedMoment/Challenge.lean)，落点 `ProjectedMoment/`。单轴和活动平面共用一条等价式，允许逐点不同维数及未改动的任意有界对称先验。这里比较全部单项矩，不要求整表随机序。
2. [`Susceptibility.WeakBond`](https://github.com/ACACIA0047/constructive-qft-comparator/blob/fb55ce0a98a6d5dd5cb190909eeb77250294f1ad/QFTModel/ONModel3D/StatisticalMechanics/Susceptibility/WeakBond/Challenge.lean)，落点 `Susceptibility/WeakBond/`。`induced_decay_and_threshold` 使用各分量的等强表。`weak_bond_decay` 则要求强度逐边独立选择，常数先于维数。后者可先交 $N\ge3$ 的直接部分。XY 的外部数值输入若无可用 Lean 证明，保留单列缺口，不能以该输入为公理验收全称。

## 固定自旋、符号簇与有序配对路径

排在投影单项矩与弱键衰减之后，既有工作不变。五条题面固定在 `604df54d`，逐条按[输入](input/README.md#pinning-sign-clusters-and-pairing-paths)验收。主要目录相对 `ONModel3D/StatisticalMechanics/`。符号簇和配对路径各有两条题面，分别复用相应定义。

1. [`ExternalField.Pinning.magnetization_comparison`](https://github.com/ACACIA0047/constructive-qft-comparator/blob/604df54d675a4027623e7781dda7c709e92128c7/QFTModel/ONModel3D/StatisticalMechanics/ExternalField/Pinning/Challenge.lean)。任意有限图、$N\ge2$。同时固定一批自旋，代价与点数无关，保留相对比较的两个方向。
2. [`Susceptibility.Sprinkling.Connection.separation_bound`](https://github.com/ACACIA0047/constructive-qft-comparator/blob/604df54d675a4027623e7781dda7c709e92128c7/QFTModel/ONModel3D/StatisticalMechanics/Susceptibility/Sprinkling/Connection/Challenge.lean)。自由有限格图与偶周期立方盒，$2\le N\le4$ 用原两组固定点，$N\ge5$ 保留不交扩大取最小值。两组共用同一份实际开边及其时钟。
3. [`Susceptibility.Sprinkling.volume_lower_tail`](https://github.com/ACACIA0047/constructive-qft-comparator/blob/604df54d675a4027623e7781dda7c709e92128c7/QFTModel/ONModel3D/StatisticalMechanics/Susceptibility/Sprinkling/Challenge.lean)。只在 XY 自由态，$\beta_\chi\le\beta\le\beta_c$，不预设两个端点相等。旧路只要求点在已达集内。对旧可达集的每个可测事件验条件界，路径可走出计数盒。
4. [`Susceptibility.RootedPath.transform_comparison`](https://github.com/ACACIA0047/constructive-qft-comparator/blob/604df54d675a4027623e7781dda7c709e92128c7/QFTModel/ONModel3D/StatisticalMechanics/Susceptibility/RootedPath/Challenge.lean)。有序 $N\ge3$，有界总代价下比较按停留时间取根的两种局部变换。不要求各自全列局部收敛。
5. [`Susceptibility.RootedPath.Profile.joint_profile`](https://github.com/ACACIA0047/constructive-qft-comparator/blob/604df54d675a4027623e7781dda7c709e92128c7/QFTModel/ONModel3D/StatisticalMechanics/Susceptibility/RootedPath/Profile/Challenge.lean)。同一有序相给定时长和步数的两个系数。普通取样、按时间取根、前缀平均共用同一组路径权。预选点权和边权后，前缀时刻可由路径决定。

## 有限图净流与 XY 绕数

排在固定自旋、符号簇与有序配对路径之后。版本 `c6390262` 的[净流与耦合](https://github.com/ACACIA0047/constructive-qft-comparator/blob/c63902625c68b7fe0d9463a1cfdc37988d6e831c/QFTModel/ONModel3D/StatisticalMechanics/Susceptibility/ChargeFlow/Challenge.lean)、[绕数](https://github.com/ACACIA0047/constructive-qft-comparator/blob/c63902625c68b7fe0d9463a1cfdc37988d6e831c/QFTModel/ONModel3D/StatisticalMechanics/Susceptibility/ChargeFlow/Winding/Challenge.lean)按[三条原型](input/README.md#edge-flow-and-winding)分项验收。主要落点为 `ONModel3D/StatisticalMechanics/Susceptibility/ChargeFlow/` 及其 `Winding/`。

* `xy_charge_transport` 对任意中性背景作一单位移荷的顶点简单路耦合，保留同一路的逐点访问界和任意正整数增量的平均净流极值。`edge_extrema` 对每个 $N\ge2$ 固定终点比较所有起点，$N\ge3$ 另有固定自旋的横向修正。
* `odd_winding` 固定环厚比例，真空版含 $\beta_\chi$。任意中性背景和弱观测的逐份版取 $\beta>\beta_\chi$，保留同一组正下密度的二进半径。

## 证明复用

先对照[覆盖范围](work/COVERAGE.md)、[已有论证](input/README.md#research-arguments)和本次目标的完整量词。已有候选证明时，优先把它写成 Lean，按需核对当前步骤的前提。可直接调整局部证明。只有新路线明显能立即闭合且优势很大时，才改走新路线。若确实缺少实质数学论证，写清所缺的命题和引用位置，交给研究端，同时继续能独立推进的部分。

上文各目录说明成果放在哪里。为复用证明，可以修改本仓任何相关 Lean 实现，保持题面含义和原有定理成立。例如，若一个结果原来只在特定温度使用，而证明适用于更大的温区，可以在原处提取一般引理，用它保留原定理，并从新模块直接引用。并行时由主端协调同一文件的修改，共用引理由一处提供。

查找已有的声明或更强的定理，尤其注意单分量与 Ising 的对应。可在仓根用 `../../Data/three-dimensional-ising--lean-index/lean-find --on <关键词>` 查询本工程、固定版 Ising 和 Mathlib 的声明，用默认模式查 [Ising 开发树](../../README.md#reusing-ising-proofs)。常用的概率、遍历论和分析工具也查 GitHub 上的 Lean 库。检索命中后，对照假设、归一化、极限顺序和共同见证，在实际导入环境用 `#check @<声明全名>` 和 `#print axioms <声明全名>` 核对。引用外部实现时保留出处和版本，核查许可证与工具链兼容性。

## 并行与验收

可以将独立的引理、构造或库检索交给子代理。分工时写清已有论证的位置、目标声明、依赖和各自负责的文件。主端负责公共接口、合并及最终验收。多路写作共用一个 Lake 工程，按依赖顺序调度编译，避免多端同时重建同一批模块。

按改动模块做增量检查，使用对应的单文件工具或在仓根运行 `lake build +<模块名>:olean`，再检查受影响的下游。按可独立核对的批次提交各自的改动，交付时注明提交、声明全名、检查范围与缺口。以各项目标注明的完整题面和版本为准，区分已证分项与完整结论。

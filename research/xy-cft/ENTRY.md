# 三维 XY 自旋场的全格距判据

## 目标

对三维最近邻、零场铁磁 XY，先在自由磁化率阈值 $\beta_\chi$ 取全格自由态 $\nu$。沿全部正实格距 $a\downarrow0$ 考察向量场 $S_a(f)=a^3\sum_x f(ax)\cdot s_x$。本单元证明判据及其推论。全格距收敛本身、共形性和 $\beta_\chi=\beta_{\rm ord}$ 均未作为已知结果。

首批采用[归一化与唯一性](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/ddcdecfaf71cca2b2dc1d7171638d3cada91c177/research/ising-to-o-n/work/xy-cft/normalization.md#L3-L46)及实际引用。固定任意非零实 Schwartz 探针 $p$，用第一分量定义 $b(a)=\|S_a^1(p)\|_2$。证明小格距时 $b(a)>0$。写 $\Phi_a=S_a/b(a)$，粗格距遇到零分母时取原场。这一约定不改变聚点。

* **全列判据。** 证明 $\Phi_a$ 的序列弱聚点集非空，且下列条件等价。某个确定性正函数 $z(a)$ 使 $z(a)S_a$ 有非零全弱极限。$\Phi_a$ 的弱聚点至多可数。该聚点集是单点。任意两种正单位和两列趋零格距下的非零弱极限仅差正倍数。最后一项也可以用任一固定的非零竞争极限作参照，特别是已知的非高斯子列极限。
* **成立时的结论。** 在同一探针单位下证明全律与全混合矩收敛、伸缩律、$1/2<\Delta\le3/4$、非高斯边缘、每方向四窗严格亏损与同一联合重构的同分量截断四点非零。任意正函数 $w$ 在任意趋零格距列上若只给出非零弱极限，则原列的 $w(a)b(a)$ 趋于唯一的正常数 $c$，极限为 $c\Phi$，各阶矩随之收敛，所有重构在 $n$ 阶按 $c^n$ 比例变化。保留同一态和单位，禁止在结论中再抽列。重构的唯一性见[竞争极限](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/ddcdecfaf71cca2b2dc1d7171638d3cada91c177/research/ising-to-o-n/work/xy-cft/transfer.md#L29-L36)。

## 交付顺序

前三批以题面仓中 `Planar.Scaling` 的声明为准。第四至六批采用 `Planar.IntegerCharge` 下的声明，依次考察格点估计、全极限条件下的二荷指数和同一指数的强融合。第七批是第四批的热力学推论，第八批在第六批上识别格点二次谐波。第九批独立处理一条子列上的条件共形与应力。第十批加强第四批的格点下界，先单列有限图上的独立结果。第十一批以一条共形子列为条件研究径向荷谱。各批分开验收，先交前一批，保留原声明。共用格点场、联合重构和尺度作用的定义沿用原命名空间。

1. **归一化与标度。** 题面版本 `05dfa3adc480116a0ee90434f7c92ae1ccf74996`。证明 `full_limit_iff` 与 `scaling_of_full_limit`。第二条上端为 $\Delta\le3/4$。
2. **严格端点与同号点裂。** 题面版本 `dc36b749ea1d82faea51a668cc2bc03a4c791b17`，`Collision.strict_dimension_and_collisions`。见[严格端点](input/README.md#严格端点)。已由[第二批证明](https://github.com/TheorySwampland/three-dimensional-o-n-model--lean/blob/a5855d19b2c1a499d1bbb7d3e1c3432aa71d3608/ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Result.lean#L18-L27)按原型验收，指纹 `5b29b867e7b4d088`。在第一批的非零全弱极限条件下，给出同一正单位和极限场，使 $1/2<\Delta<3/4$，分片常值二点局部平方收敛，且每个 $k\ge2$ 的两组同号磁窗在不同中心各自收缩时，平衡矩趋零。复磁场二点系数为一。先取格距极限，再收缩测试。无需共形性。
3. **局部首零点判据。** 题面版本 `e93dd8278ab4c193a3861261213a2a5a84f57612`，`FirstZero.full_limit_iff_local_convergence` 与 `FirstZero.conformal_limit_iff_inversion_test`。见[两个格距](input/README.md#两个格距)。前者在任一有界非空开域中检验首参数，[原证明](https://github.com/TheorySwampland/three-dimensional-o-n-model--lean/blob/0e7c70a9fe32d3b0f4fadd46f90f2f7704d783f5/ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Result.lean#L19-L37)已按 `a7f41ee0e8bd73fc` 验收。后者取反演保持的球和加权反演不变的主窗，两个格距独立趋零，只比较差的正部。单位二点按每个实分量各自取一。[反演等价式](https://github.com/TheorySwampland/three-dimensional-o-n-model--lean/blob/c3897a60fed3654c34491fcecc7e92c30be8e58d/ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Inversion.lean#L15-L26)已按题面 `c66d0ec3601611f0` 验收。解答指纹 `05b644601afc2c07` 的两项辅助证明差别及定义等价核验见[验收记录](https://github.com/ACACIA0047/constructive-qft-comparator/blob/303b0f03a57cd37c591577ff89dd92ac6d79b049/QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/README.zh.md)。只证明等价关系，原模型是否满足测试仍待研究。
4. **二荷振幅和平方泡图。** 题面版本 `303f77d0765103047949a6f852407107f8819ab6`，`charge_two_power_bound` 与 `box_and_bubble_growth`。见[格点估计](input/README.md#二荷振幅和平方泡图)。对每个正整数 $R$，$\sqrt{K(R e_1)}$ 相对 $X_R/R^3$ 衰减一个幂次。对每个 $R\ge2$，$H_R=\max_{1\le r\le R} X_r/r^{3/2}$ 至少按 $R^\epsilon$ 增长，在 $R$ 处的平方泡图至少按 $R^{2\epsilon}$ 增长。两题都不以全格距收敛或前三批的条件为前提。
5. **二荷指数。** 题面版本 `f7f5209a29900641709cecced7c4045ea35e466d`，`Exponent.charge_two_exponent`，指纹 `f8dcf6d2b0ab1a4b`。见[二荷指数与独立宽度](input/README.md#二荷指数与独立宽度)。在首批 `HasFullLimit` 下，固定同一复场二点单位，存在 $\alpha>0$ 使 $2\Delta+\alpha\le3/2$。同一个 $\alpha$ 出现在任意整数尺度比趋于无穷时的一致幂次、任意格点方向的二荷指数，以及连续场两个独立宽度的四窗与首零点亏损中。
6. **同号点裂与强融合。** 题面版本 `e1120feec9837953f75eba710233bc4132486449`，`Exponent.Fusion.charge_two_fusion`，指纹 `4e9001c508993db1`。见[强融合](input/README.md#强融合)。沿用第五批的前提与结论，同一归一化、极限场律和 $\alpha$ 还给出 $\Psi(x)=\lim_{h\to0}|h|^{-\alpha}Z(x)Z(x+h)$，二点系数严格为正。任意有限多次插入，位移独立趋零。要求分离中心紧集上含任意中心导数的收敛以及同侧每个词按反射范数强收敛。
7. **等温线与磁化率。** 题面 `b295a9d989b539a407bf8c17b547d042d06eba3b`，`Planar.Response.strict_response_bounds`，指纹 `ec787de3bf850315`。见[两条响应下界](input/README.md#两条响应下界)。沿用第四批的格点估计。固定 $\beta_\chi$ 下的沿场磁化至少为 $c h^{1/(3+\eta)}$，零场单分量磁化率在 $\beta_\chi-t$ 至少为 $c t^{-1-\kappa}$。$\eta,\kappa>0$，两个参数独立。无全极限、临界指数存在或阈值相等的前提。
8. **格点二次谐波的极限。** 题面 `8ab1f0baae188695a3df5ea945b2b1e014802b05`，`Planar.IntegerCharge.Exponent.Fusion.Harmonic.second_harmonic_limit`，指纹 `aabb785e142e6b80`。见[格点二次谐波](input/README.md#格点二次谐波)。与第六批同一磁场、单位、指数和反射空间。证明 $b_{tR}/b_R\to t^{-D_2}$ 在正紧段上一致，原格二次谐波的全部分离混合核收敛到 $\Psi/\sqrt{c_2}$ 所给的核。对涂抹后的全格距联合律和全混合矩，区分 $D_2<3/2$ 的局部平方和 $D_2=3/2$ 的独立复白噪声。 同批先用[全极限下的严格版](https://github.com/ACACIA0047/constructive-qft-comparator/blob/a2a3e14574036fa8ff97c3e351aed3b17fd275c9/QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Fusion/Harmonic/Strict/Challenge.lean#L38-L51)证明 $1<2\Delta<D_2<3/2$、两种轴向正规变化与联合局部平方，复用其同一见证交原声明。等号由严格上界排除，可省去白噪声分支的另行构造。
9. **四点共形判据与格点应力。** 题面 `217912dd2f8457bdb6c69d2b89a09a43244dcf6c`，`Planar.Stress.conformal_stress_of_four_point`，指纹 `9b43f9a4499073bc`。见[四点共形判据](input/README.md#四点共形判据)。固定一条格距列，磁场有非零弱极限。前提为实分量单位二点无接触、维数在 $(1/2,1)$、四点共形和四磁腿剪切系数 $B>0$。结论为同一列全部磁矩与场律共形，面对角自旋给出格点应力二点系数及单次插入 Ward 恒等式。无须假定高阶伸缩律或格距全列收敛。
10. **有号源与所有半径的盒和。** 题面版本 `632b2c0ef71ce4bf0558a5f3394cf7a5054312e3`。见[有限图与立方盒](input/README.md#有限图与立方盒)。`StatisticalMechanics.SignedSource.max_response_eq_cut` 给任意有限无自环铁磁 XY 图的有号源最大响应。`Planar.IntegerCharge.Growth.box_growth_at_every_radius` 给 $\beta_\chi$ 全格自由态的 $X_R\ge cR^{3/2+\tau}$，所有正整数 $R$ 共用 $0<\tau<1/2$ 和 $c>0$。两条分别验收。无需假定任何连续极限或两个阈值相等。
11. **电荷凸性与径向谱隙。** 题面版本 `fb324277147d41b99a6683ec177ed509e777db99`，`IntegerCharge.Radial.charge_convexity_and_gap`。给定[一条共形子列](input/README.md#径向荷谱)，在同一磁词空间中给出 $0\le L_{k-1}+L_{k+1}-2L_k\le M_k-L_k\le1$，严格凸处有单重标量基态。无需证明这类子列存在，不以径向谱离散或应力非零为前提。

## 逐点估计与角流

两条[独立补充题](input/README.md#逐点估计与角流)沿用已有定义和次序，在前述各批之后单独验收。`Growth.pointwise_two_point_lower_bound` 取 `2c8560ef` 的严格幂次版，适用于 $\beta_\chi$ 自由态的每个格点，与第十批共用有限图极值论证。`Current.current_lower_bound_of_full_limit` 只要求某正单位下磁场有非零全弱极限。格点的两向角流下界不需要预先构造连续流。主要落点分别是第十批的 `Growth/` 与 `ONModel3D/QuantumFieldTheory/SpinField/Planar/Current/`。

## 谱底与角流的补充题

接在已有两条补充题之后，按[输入与假设](input/README.md#谱底与角流的补充题)逐条验收。沿用原 `Current/`、`IntegerCharge/Exponent/` 与 `IntegerCharge/Radial/`，不改在途声明。

1. `Current.current_lower_density`。在 $\beta_\chi$ 的全格自由态，原点二进前缀下密度严格超过 $3/4$，同时给出全部带内整数距离的两向角流下界和盒和增长。只有升级到全距离时加半盒比条件。
2. `IntegerCharge.Radial.charge_ground_law`。接第十一批同一共形子列和径向空间。一般情形谱底投影秩至多一。$B>0$ 时各荷有基态且相邻磁跃迁非零。荷二谱隙有三条独立充分条件，分别为 $B>0$、非零全格距弱极限、非高斯且前三个正荷取到谱底并有两个非零相邻跃迁。
3. `Current.spectral_edge_of_bounded_twist` 与 `Current.current_bounds_of_bounded_twist` 用同一个临界标准柱界。两条分别给出全部聚点的谱底和原格全距离估计。假设中的柱界本身仍待证明。
4. `IntegerCharge.Exponent.charge_two_susceptibility`。在 $\beta_\chi$ 自由态，原格二荷盒和 $Y_T$ 对全部充分大半径至少为 $\exp(c(\log T)^{1/3})$。此题与第五批共用二荷二点定义，无全极限前提。优先接[正幂版](https://github.com/ACACIA0047/constructive-qft-comparator/blob/ecd0229752b13e03114a49a54f5715c57e65b133/QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Challenge.lean#L34-L46) `charge_two_power_growth`。所有充分大的半径有 $Y_R\ge R^{\eta_0}$。正下密度的同一批二进指标还有轴向二荷幂下界和盒四阶亏损。较弱的下界复用同一证明。
    * **同列重构。** 正幂版之后接 [`Companion.exists_joint_harmonic_limit`](https://github.com/ACACIA0047/constructive-qft-comparator/blob/878e5ff4ccc7d81e276f6ac0d8df32b83a9e1817/QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Fusion/Harmonic/Companion/Challenge.lean#L12-L26)，见[输入](input/README.md#同列重构)。自旋与真二荷共用一份格点构形、一条子列、一个四实分量联合律和同一重构。双向复返只要求对其中一份联合律成立。无第五至八批的全格距前提。主要落点 `IntegerCharge/Exponent/Fusion/Harmonic/Companion/`。
5. `IntegerCharge.Radial.strict_charge_convexity`。同一条共形磁场子列，剪切系数 $B>0$ 就给全荷严格凸性和各扇区基态之上的谱隙。两种内部流情形都要覆盖，无需柱曲率界。
6. `Current.spin_one_of_bounded_twist`。第九批的四点输入和标准柱界给同一四点函数的自旋一系数 $B_J>0$。独立验收。
7. `Current.current_band_of_spin_growth`。在 $0<\beta\le\beta_\chi$，一次磁盒和增长或轴值与盒平均可比，就在相应距离区间同时给出两种角流下界。常数及起始半径先于逆温选取。

## 两个原格反演检验

[题面](https://github.com/ACACIA0047/constructive-qft-comparator/blob/e321c906b47ecc50fe6234354808cc74f46c1aa4/QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Inversion/Challenge.lean)与[题源](input/README.md#原格反演检验)接在上述补充题之后，主要落点为 `ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Inversion/`。前三批次序不变。沿用第三批共同的全极限结论，再接第二批已证的严格上端。三项都只证给定的条件命题，格点检验本身能否通过仍待研究。

1. `conformal_limit_iff_response` 比较两份独立自由态。每次比较取同一个候选维数，两个格距独立趋零。求导作用于配分函数比。
2. `conformal_subsequence_of_reversal` 在同一份构形上依次记录含窗号的一位回答。连续二进前缀上加性检验量除以表长的下极限为零，只需选出一条非高斯共形子列，沿用原盒单位。
3. `conformal_limit_iff_reversal` 先固定探针，用两份方差逐行拟合维数。所有相邻半径比至少为二的实半径表统一满足次线性估计，才是与全极限等价的版本。两条倒序题共用实现。

## 固定格步应力

[固定格步题面](https://github.com/ACACIA0047/constructive-qft-comparator/blob/d866bd00be78b712e1d720880a60a9087f89270a/QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Fixed/Challenge.lean#L17-L31)与[输入](input/README.md#固定格步应力)接在原格反演检验之后。复用第九批的磁场律、剪切系数和归一化，主要落点为 `ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Fixed/`。本题额外假设全格距共形磁场、标准柱曲率界和一次双壳匹配。固定与可变宽度共用同一份分离核及单应力 Ward 泛函。原第九批只取一条子列，仍按其原假设独立验收。

## 局域绝对磁化

[三条声明](https://github.com/ACACIA0047/constructive-qft-comparator/blob/b2b0a3859fd13b52f3bc41a3b1c02c816f6fe2ce/QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Inversion/Absolute/Challenge.lean)及[输入](input/README.md#局域绝对磁化)接在固定格步之后，主要落点 `ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Inversion/Absolute/`。共用同一自由态的磁化读数，按顺序分开验收。

1. `full_limit_iff_absolute_ratios` 在任意一个开球上固定参考窗。判定非零全格距极限存在，不要求反演。
2. `conformal_limit_iff_absolute_comparison` 在反演不变球内用同一个稠密窗表比较绝对矩。两个极限独立，候选维数是输入。
3. `conformal_subsequence_of_imbalance` 在同一构形上作符号比较，一列前缀适用于固定锐角锥内所有双窗。要求全体经验极限支撑上的共形维数相同，另有一条非高斯共形子列。此条不要求全列极限。

## 原格荷与角流

接在局域绝对磁化之后。按[输入](input/README.md#原格荷与角流)分开验收，复用原有谐波、径向空间和单键流的定义。四题均固定 $\beta_\chi$ 自由态。复用第八批的严格上界。全荷与角流另需全格距共形磁极限、标准柱曲率界及单盒恢复。主要落点均相对于 `ONModel3D/QuantumFieldTheory/SpinField/Planar/`。

1. [二荷严格端点](https://github.com/ACACIA0047/constructive-qft-comparator/blob/673569a09cc9237a1826b36d1ec21940ff62fe7d/QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Fusion/Harmonic/Strict/Challenge.lean)。`IntegerCharge/Exponent/Fusion/Harmonic/Strict/`。正剪切版按原型验收，复用第八批严格版及第一批的极限识别。两条路线只需一份严格上界证明。
2. [全整数荷](https://github.com/ACACIA0047/constructive-qft-comparator/blob/673569a09cc9237a1826b36d1ec21940ff62fe7d/QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Radial/Character/Challenge.lean)。`IntegerCharge/Radial/Character/`，另取单盒恢复，不加 $B>0$。按各荷的实际轴向幅度取单位，共用磁词给出的径向空间。高荷只要求互离核及差商。
3. [真实角流](https://github.com/ACACIA0047/constructive-qft-comparator/blob/6bdb843f8f3a354d79d5517761c6727abd886276/QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/Current/Canonical/Challenge.lean)。`Current/Canonical/`，复用第二条的单盒定义，实分量协方差归一。实现 `canonical_bond_current`，包含原格全列与独立宽度的磁点对极限、二点振幅、分离守恒及允许磁窗重叠的单流梯度 Ward 恒等式。
4. [单盒恢复下的固定格步应力](https://github.com/ACACIA0047/constructive-qft-comparator/blob/a2a3e14574036fa8ff97c3e351aed3b17fd275c9/QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Fixed/Challenge.lean#L38-L53)。`Stress/Fixed/`，沿用实分量二点系数为一的全格距共形极限、标准柱界和单盒恢复。四点核和 $B>0$ 都放在结论中。与原双壳匹配路线共用应力核和 Ward 接口，按各自的前提独立验收。

## 径向大荷与平面压强

接在原格荷与角流之后，前面顺序不变。按 `537fb93f` 的[两条题面](https://github.com/ACACIA0047/constructive-qft-comparator/blob/537fb93f634c4163100c8cda4ae6a0c93fbc28c3/QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Radial/LargeCharge/Challenge.lean)及[输入](input/README.md#径向大荷与平面压强)分别验收。主要落点为 `ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Radial/LargeCharge/`。

1. `subsequence_lower_bound` 取 $\beta_\chi$ 自由态的共形磁场子列和标准柱界。实现在同一列上可抽取压强，并让每个局部一致压强聚点都给出下界。不加全格距极限、单盒恢复、径向谱紧性或实际净流收敛前提。
2. `radial_pressure_law` 用全格距共形磁极限、标准柱界及单盒恢复，沿用整数谐波题面的前提。压强系数、谱底、相邻差分和共轭用同一 $c_*>0$。每个荷先取连续极限再增大荷数。

下列三项沿用同一 $\beta_\chi$ 自由态。[补充题面与依据](input/README.md#单流投影和真实带荷律)与本组共用径向表示和压强定义。先后顺序不改变前面批次。主要落点按 `LargeCharge/` 下的子目录分开。

3. [`Projection.radial_growth`](https://github.com/ACACIA0047/constructive-qft-comparator/blob/7daaf23c7cf237e4aa1e33e6902610cf3b30fc3a/QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Radial/LargeCharge/Projection/Challenge.lean) 与第一项共用共形磁子列、标准柱界。上界不需单流取等。两个量级是 $k^{3/2}$ 和 $\sqrt{k}$，差分比较相邻荷扇区。
4. [`Projection.radial_pressure_of_projection`](https://github.com/ACACIA0047/constructive-qft-comparator/blob/7daaf23c7cf237e4aa1e33e6902610cf3b30fc3a/QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Radial/LargeCharge/Projection/Challenge.lean) 仅在这条列上另给维二单流实现及一个正高度的反射取等，保留同列的精确主项与共轭。不要添加全格距收敛、单盒恢复或双磁模板唯一性。前两项补充固定在 `7daaf23c`。
5. [`Flux.current_concentration`](https://github.com/ACACIA0047/constructive-qft-comparator/blob/6f4e2b1c88bb9ce64d3a5fbd447c6e489dcedd70/QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Radial/LargeCharge/Flux/Challenge.lean)（`6f4e2b1c`）用第二项的全格距共形、标准柱界和单盒恢复。固定两枚真谐波后，先取格距极限再撤图中截断，最后才取大荷极限。验收球面强分布上的指数集中、均值、混合矩、复矩母函数和闭集偏离上界。

## 单层预测、局部共形检验与环带屏蔽

接在前述批次之后。每组独立验收，见[题源与类型](input/README.md#单层与环带)。共用原来 $\beta_\chi$ 的 XY 全格自由态。保留原序和已锁定的题面。

1. [`Prediction.layer_prediction`](https://github.com/ACACIA0047/constructive-qft-comparator/blob/a06e91ad0db1ca606a34fe0b4040de53fa19d461/QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Prediction/Challenge.lean) 与 [`Neighborhood.local_prediction`](https://github.com/ACACIA0047/constructive-qft-comparator/blob/104d4f7127eeac7e30a856973ea09de92a2444f4/QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Prediction/Neighborhood/Challenge.lean) 直接在原格上取真半空间。先单点谐波和真一荷的线性撤噪，再接固定邻域的局部和。主落点 `Planar/IntegerCharge/Prediction/`。
2. [`Overlap.local_separation` 和 `conformal_of_overlap`](https://github.com/ACACIA0047/constructive-qft-comparator/blob/a06e91ad0db1ca606a34fe0b4040de53fa19d461/QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Inversion/Overlap/Challenge.lean) 取给定伸缩协变弱聚点、无接触单位实二点及 $1/2<\Delta<1$。无需全格距收敛。主落点 `Planar/Scaling/Inversion/Overlap/`。
3. [`Screen.Screened`](https://github.com/ACACIA0047/constructive-qft-comparator/blob/dff979e528ecede546237372a540bfb58fd94e95/QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Radial/Definition/Screening.lean) 是单独的原格假设。先接[标准柱界、轴向比较及一条共形磁列的压强系数](https://github.com/ACACIA0047/constructive-qft-comparator/blob/dff979e528ecede546237372a540bfb58fd94e95/QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Radial/LargeCharge/Screening/Challenge.lean)，再用[全格距条件的真整数荷](https://github.com/ACACIA0047/constructive-qft-comparator/blob/dff979e528ecede546237372a540bfb58fd94e95/QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Radial/Character/Screening/Challenge.lean)。主落点在 `Planar/IntegerCharge/Radial/` 的 `LargeCharge/Screening/` 和 `Character/Screening/`，共用该组定义及已有径向谱底。单流取等、单盒恢复不作此处前提。

## 接续

前三批的主要落点为仓根 Lake 工程的 `ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/`，命名空间 `QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling`。先接局部紧性、方差换元和聚点判据。共用定义取题面仓的对应文件，按工程布局映射导入，不导入待证声明。源版本与入口见[输入](input/README.md)。进度、已证范围和缺口留在本单元的 `work/STATE.md`。

优先复用[现有非高斯子列](../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Result.lean)、[任意格距列的抽取](../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Mesh/)、[联合重构](../../ONModel3D/QuantumFieldTheory/SpinField/Critical/)及[已证的 XY 幂次界](../../ONModel3D/StatisticalMechanics/PhaseDiagram/Decay/Planar/Result.lean)。旧盒单位直接乘格点和，转换到 $S_a$ 时计入 $a^3$。只读引用已有相图成果，新共用引理协调后只实现一次。

第四批主要落点为 `ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Growth/`。与严格端点共用的点裂和带号估计沿用同一实现。有限盒的前缀最大、平方和比较，以及从有限尺度折叠估计和二荷界推出两个增长下界的部分，可以独立推进。

第五批主要落点为 `ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/`。题面在公共目录中整份复用了 `Collision`、`FirstZero`、`Growth` 的定义，原命名空间和旧题指纹不变。此处仍可导入前四批已映射的定义文件，无须移动既有解答。

第六批主要落点在第五批下的 `Fusion/`。直接使用第五批定义和已证部分。先取连续自旋场，再考察场内的点裂，保留格点二次谐波和连续融合场之间的区别。原五批题面、顺序与独立验收不变。

第七批主要落点为 `ONModel3D/QuantumFieldTheory/SpinField/Planar/Response/`。采用现有自由态、正场及其温度参数。此项独立于第五、六批，涉及正场和变温比较的引理可以在第四批后复用。

第八批主要落点为第六批下的 `Harmonic/`。强 Schwartz 对偶上的四个实坐标记录同一格点配置生成的两个复场。复用第六批的 `Fusion.IsFusion`，不要求另选磁场或另抽子列。

第九批主要落点为 `ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/`。沿用自旋场和分离核接口，判据以单条子列为对象。先前各批顺序不变。原格上找到满足四点条件和 $B>0$ 的列仍属探索问题。

第十批先用 `ONModel3D/StatisticalMechanics/SignedSource/`，再接第四批 `Growth/`。第四批的原声明和指纹保留。可复用第四批的二荷幂降及其全方向推广，前缀最大值下界本身不足以给指定半径的下界。共用引理只实现一次。

第十一批主要落点为 `ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Radial/`。沿用第二批的复二点单位，径向半群与所有整数荷扇区共同构造。此项不需要二荷指数的全列假设，和第九批的剪切系数正性独立。

## 验收

原生 Lean 增量编译。以正式题面核对同一声明的完整类型、来源和导入链，仅使用标准三公理。先交能够独立核对的完整判据。条件推论、已证特例与全称结论分开登记。

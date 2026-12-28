# 三维 XY 临界场的 Lean 形式化路线图

[交付目标](#交付目标) · [已有证明](#已有证明) · [依赖图](#依赖图) · [磁场主线](#磁场主线) · [应力张量](#应力张量) · [Ising 对照](#从-ising-复用的入口) · [首批分工](#首批分工) · [验收](#验收)

**先证明一只非零探针下的磁场聚点集是单点。** 这一步用 [X1462 的候选证明](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/uniqueness.md)。一旦选定极限，就能调用已有的全格距定理，接上逐聚点的共形性。连续应力与格点应力可先对一份给定的共形磁极限开展工作。

本文给出从格点输入到共同极限的证明顺序。研究依据见[结果与依赖清单](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/result.md)和[从 Ising 到 XY 的证明图](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/rigidity/README.md)。**唯一性和应力构造是待独立复核的研究推导。** [已有证明](#已有证明)单列解答仓中已验收的 Lean 结果。

## 交付目标

取 $\mathbb Z^3$ 上最近邻铁磁 XY，零外场，逆温度为自由磁化率端点 $\beta_\chi$。固定任意一份满足 `IsFreeBoundaryState betaChi ν` 的全格态及 `IsRawField S`。原始场包含格胞体积，格距取所有正实数。

| 记号 | 要证明的数学结论 | 对下游的作用 |
|---|---|---|
| U | 对任意非零实 Schwartz 探针 $p$，把第一分量的探针方差定为一，两个分量的联合场律聚点集恰为单点 | 对应研究稿中的 W。一个 $p$ 的单点性即足以启动全格距判据 |
| C | 一个确定性正单位 $z(a)$ 在所有正实格距 $a\downarrow0$ 上给出非高斯共形磁场律 $\mu$，$1/2<\Delta<3/4$。同一场实现混合矩、互离核和联合 OS 与 Wightman 重构。每个实分量的二点系数为一 | 分类其它正单位的非零极限，向应力构造交付同一份场和磁四点核 |
| T | 用磁场的六对面对角点裂构造连续应力。互离处有任意磁场和应力混合核，任意重叠磁窗上有单应力的分布 Ward 等式 | 用四点读数和 Ward 等式统一 $C_T$ 和符号 |
| L | 固定两个充分大的有限格步模板，先用实测慢变因子校准，再由 [S1–2](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-stress/unit.md)换成两个正常数。保持 T 的分离核、差商与单应力泛函 | 从原格自由态同时实现磁场和应力。常数随所选基准而定 |

这里的“唯一”分两层。U 固定了探针和方差。C 允许改用任意确定性正单位，若原列的弱极限非零，则原列乘子比有唯一的正常数极限。给定单位后，所有颜色和所有阶数都使用同一个乘子。

### 先统一三个磁单位

$$
    S_a(f)=a^3\sum_{x\in\mathbb Z^3}f(ax)s_x,\qquad
    b_p(a)=\|S_a^1(p)\|_2,\qquad
    Z=\Phi^1+i\Phi^2 .
$$

| 使用处 | 约定 | 在 Lean 中要传递的等式 |
|---|---|---|
| U 和紧性 | 探针单位 $z_p=1/b_p$，细格距上 $b_p>0$ | [probeUnit、clusterLaws](../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Definition.lean#L40)。粗格距的零方差情形沿用既有的正值延拓 |
| 碰撞、二荷与部分热表 | $\langle Z(x)\bar Z(y)\rangle=\lvert x-y\rvert^{-2\Delta}$ | [复场单位](../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Definition.lean#L32)下每个实分量系数为 $1/2$。盒和单位 $v_n^2=X_n/n^3$ 还须用单位距离二点标定 |
| C、T 和 L | $\langle\Phi^i(x)\Phi^j(y)\rangle=\delta_{ij}\lvert x-y\rvert^{-2\Delta}$ | [实分量单位](../../ONModel3D/QuantumFieldTheory/SpinField/Definition/Conformal.lean#L50)。复场单位的磁场和格点乘子都乘 $\sqrt2$，$k$ 条磁腿的矩乘 $2^{k/2}$ |

在探针单位下设单色极限二点系数为 $c_p>0$。令 $z=z_p/\sqrt{c_p}$，场律、混合矩、重构及分离核一起换元。若用另一套存在性定理选出的单位，先用[竞争单位分类](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/normalization.md#只需要哪一种唯一性)认回同一场及原列乘子比。

## 已有证明

下列入口按解答仓 [5ed57219](../../README.md) 及其[验收记录](work/STATE.md)定位。先分清两个逆温度。

* [Critical.exists_nonzero_qft_limit、exists_euclidean_mesh](../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Result.lean) 给一般分量数的临界态和重构入口。[NonGaussian.exists_non_gaussian_xy_limit](../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Result.lean#L17) 直接在 XY 的 `betaChi` 给非高斯子列。后一条不包含 U。
* [planar_threshold、state_at_chi](../../ONModel3D/StatisticalMechanics/PhaseDiagram/Threshold/Result.lean#L35) 以及 [input_at_chi](../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Mesh/Boundary.lean) 是将磁化率端点接入底层估计的入口。`betaChi ≤ criticalBeta 2` 不提供反向不等式。若先得到指定自由态的结论，用[自由极限唯一](../../ONModel3D/StatisticalMechanics/Cylinder.lean)移到输入 $\nu$，不要求所有 Gibbs 态相同。

若要从零前提开始，可从非高斯子列定理只取 $0<\beta_\chi$、$\nu$ 及其自由边界性质。另用 [Critical.exists_unique_latticeField](../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Lattice.lean#L54) 取单位函数恒为一的原始场 $S$。子列定理交付的场已经乘过格点单位，直接代入 $S$ 会重复归一化。

### 已验收的八项

| Lean 入口 | 已经给出的内容 | 还需什么 |
|---|---|---|
| [full_limit_iff](../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Criterion.lean#L17) | 探针最终非退化、聚点非空、`HasFullLimit` 与单点性、可数性及正倍分类等价 | 代入 U 的单点证明 |
| [scaling_of_full_limit](../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Result.lean#L23) | 全探针收敛、全矩、非高斯、四阶亏损、联合重构和竞争单位，$1/2<\Delta\le3/4$ | 前提是 `HasFullLimit`，仍要接共形核与严格上端 |
| [strict_dimension_and_collisions](../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Result.lean#L18) | $1/2<\Delta<3/4$、复场单位、局部平方收敛、碰撞消失 | 以 `HasFullLimit` 为前提。不可提前送入 U 的证明 |
| [full_limit_iff_local_convergence](../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Result.lean#L19) | 局部首零点收敛判据 | 可作 U 的备选入口，需另证检验 |
| [conformal_limit_iff_inversion_test](../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Inversion.lean#L15) | 指定维数下的球内反演判据 | 要求该题的 GaussianProbe、球和源的条件 |
| [charge_two_power_bound](../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Growth/Result.lean#L18) | 真实二荷振幅相对普通盒平均的正幂降 | 全半径的两尺度比另证 |
| [box_and_bubble_growth](../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Growth/Result.lean#L27) | 前缀最大值及指定半径平方泡图的下幂 | 前缀最大不能直接改成指定半径 |
| [charge_two_exponent](../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Result.lean#L15) | 荷比指数、二荷二点指数与融合界 | 前提是 `HasFullLimit`。与自旋场同用复单位 |

[原有工作](ENTRY.md#交付顺序)还包括二荷强融合与局域平方、逐点二点下界、二荷和增长及共同子列。使用前按当前证明状态核查。两个正密度的半径集可能不交，各自可抽子列也不保证能用同一列。

## 依赖图

箭头表示证明中的输入方向，只画主要依赖。同一项原格估计供多条路线引用。图中 C 到应力的箭头表示最终代入共同的磁极限。在给定共形磁极限的条件下，应力这条线可以先做。

~~~mermaid
flowchart TD
    G["格点比较、增长、柱曲率"] --> P["真盒恢复和实际分隔"]
    G --> B["平面熵、物理表示"]
    P --> B
    P --> S["逐聚点无散变分与含迹应力"]
    B --> K["X1081 全部临界聚点共形且同势"]
    S --> K
    K --> A["X1304 排除额外荷的三次正底后可选择"]
    K --> E["真实热键与第一单态 X1450"]
    K --> F["四臂与中带删弱"]
    F --> E
    E --> O["同一列上的热律与有限热表"]
    O --> H["He4 固定内偶极的响应上界"]
    G --> R["Rh1–5 同温行列和长程分隔"]
    R --> V["Rh6–7 连续伸缩轨道的两端共形"]
    S --> V
    B --> V
    V --> D["Ir8 移动首单态的协方差下界"]
    O --> D
    H --> M["固定正剂量的缩放质量下界"]
    D --> M
    F --> Z["Te7 额外低荷迫使所有剂量共用质量上界"]
    O --> Z
    Z --> X["排除非磁三次正底"]
    M --> X
    A --> U["U 磁场聚点单一"]
    X --> U
    U --> C["C 同一共形磁极限及竞争单位"]
    K --> C
    C --> N["给定一份实分量归一的共形磁极限"]
    N --> T["T 连续应力与四点定标"]
    P --> T
    G --> T
    T --> L["L 两种固定格点模板与慢变因子"]
    P --> L
    G --> L
    L --> J["S1–2 逐型换成正常数"]
    S --> J
    I["临界自由态和原始场"] --> Y["同一组磁场与应力见证"]
    C --> Y
    J --> Y
~~~

有两处需要在模块边界上防止循环。

* 底层只量化一列格距、一个极限和这列上的真角记录。保存当温的热力学极限、温度列、取定的自由超滤及事件域。把“所有临界聚点具有这个性质”作为上层定理。U 以前的定理不能要求 `HasFullLimit`、唯一的磁维数或共同谱。变温版本更不能调用 U。
* 应力在证明中出现两次。第一次由磁记录和无散运动构造一个有可能带迹的守恒张量，用迹判定共形性。第二次在确定的共形场上做归一化、应力插入和格点实现。前者不能导入以 C 为假设的应力结果。后者要把新插入与前者的无迹极限辨认。

## 磁场主线

### 原格和真实报告

| 待证接口 | 研究证明入口 | 输出应能单独调用 |
|---|---|---|
| 两种增长 | [当温纪录](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/reheat/record.md)、[单根常数](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/reheat/root.md)、[临界 X362–364](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/result.md)、[二荷区间](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/aperture/interval.md) | 在临界，对全部 $1\le r\le R$，普通盒和之比夹在 $(R/r)^{3/2+\eta}$ 和 $(R/r)^{2-\eta}$ 的固定倍数间，二荷盒和有相对正下幂。临界先证，变温的单根证明使用临界柱界 |
| 柱和压强 | [单柱](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/cofinal/trace.md)、[周期压强](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/cofinal/bound.md)、[自由环](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/twoleg/annulus.md) | H 即 `Current.BoundedTwist`，早期正场压强检验在本文写作“自由环检验”。周期余项上界要能送入物理能带核性和熵估计 |
| 真盒和多盒 | [实际精度](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/twoleg/design.md)、[分段分隔](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/twoleg/ramp.md)、[单盒](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/aperture/cube.md)、[多盒](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/aperture/local.md) | 正距真盒间联合密度强 $L^1$、平方根强 $L^2$、互信息收敛及条件期望强收敛。允许开外部和移动盒面。保留全部真角测试的统一性 |
| 物理面 | [面角](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/armmotion/subsequence.md)、[小片循环](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/cofinal/open.md)、[条件积](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/armmotion/product.md)、[四孔](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/armmotion/four.md)、[紧交换群](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/comparison/symmetry.md) | 物理空间含磁空间，磁投影由共同紧群平均给出。分清原格内部 $O(2)$ 的权和固定所有磁观测的额外特征标 $\chi$ |

[单盒恢复](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/aperture/cube.md)在一只给定盒上先选生成磁记录的分箱列。给定误差，充分细的每档分箱均允许再取格距门槛，最后统一控制所有值在 $[0,1]$ 的盒内读数。分箱和门槛均不能依赖这次读数。先证沿实现列的[镜像二次式](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/entropy/grid.md#同一立方体的镜像二次式)，给定全格距磁极限后固定同一磁律选连续性分箱，用反证抽列升成全格距量词。

### 先证逐聚点结论

1. [双网](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/pulse/rigid.md)、[镜奇增益](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/oddgain/mirror.md)、[五点恒等式](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/pairsector/chain.md)与[无散 Ward](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/pairsector/shear.md)给对称无迹部分 $T^0$。用[标量原函数](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/pulse/trace.md)补成守恒张量 $T$，取 $\theta=\operatorname{tr}T$。完成[同区从属](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/pulse/domain.md)与[单插入接触](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/pulse/contact.md)，再证明[判据](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/pairsector/orbit.md#迹的单个正数)
    $$
       \left\|e^{-H_P/2}\theta(0)\Omega_P\right\|^2=0
                     \quad\Longleftrightarrow\quad
              P\text{ 是共形磁不动场}.
    $$
    此处 $H_P$ 是实时间能量。先形式化固定平滑测量表上的恒等式，再去掉表和热隙。需留下跨聚点的连续性。
2. 从[上半壳的振幅](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/guard/amplitude.md)与[任意真角预读的分离](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/guard/square.md)得到[固定方向条带率](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/guard/strip.md)。接[斜矩形](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/comparison/tilted.md)、[直臂](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/selection/contact.md)和[物理运动表](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/armmotion/end.md)。这一组同时提供臂缺额的非负性和物理尺度上取等时的圆盘模公式。
3. [角缺额总增量](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/secant/flow.md)和[整轨取等](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/pairsector/flat.md)先处理一条连续轨道的两端。原格全尾部还要接[整圈势值](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/equator/loop.md)、[真实步校正](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/equator/step.md)和[峰宽](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/equator/peak.md)，得到 [X1081](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/equator/global.md)。交付时分别导出每个聚点共形、角势在聚点集上恒定以及速度平方可积。这三项合起来仍须经过选择定理才能得到 U。

### 先独立装好条件选择

以[单点选择 X1304](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/arrival/select.md)为中间验收点。对任一聚点 $Q$，$d_\chi(Q)$ 表实际物理空间中非平凡特征标 $\chi$ 的最低能量。允许这个空间含磁空间以外的向量，允许磁能量三有任意有限重数。用 $K$ 表示方差归一的聚点集，本节只需证明

$$
    \big(\exists Q\in K,\ \forall\chi\ne1,\ d_\chi(Q)\ne3\big)
                      \Longrightarrow K\text{ 是单点集}.
$$

建议拆成三份可以复用的证明。

* [解析驻定图](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/transport/reduced.md)、[整闭包的解析生成元](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/transport/valuation.md)与[相对配对](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/transport/force.md)给有限维漂移。先隔离解析几何输入，特别是实、复形式弧、主化与收敛理想的切换。不把形式级数的恒等式当作真实格点估计。
* [固定柱速度](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/precision/speed.md)、[实驻定参照](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/joining/compare.md)、[高阶相遇](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/arrival/meet.md)及[短路](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/arrival/path.md)给同一坐标的一步。要得到 $\xi_{s+\ell}-\xi_s=f(\xi_s)+o(\lvert f(\xi_s)\rvert)+O(w_s^2)$。只给到基点距离的高次幂，不能保证对极慢步足够小。
* [弱原函数](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/isolation/weighted.md)与[排除首出](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/arrival/select.md#排除首出)把小邻域内的累计长度压到两端项与可和尾，补齐有界时间偏移。这一步是任意磁重数的 X1304。较早的 X1296 只有附加秩条件下的结论。

### 在单个临界聚点处理温度

以下各页都先固定临界聚点 $Q$ 的实现列。热键 $U(x)$ 是最近邻点积减临界均值，$p_n^2=\langle U(0)U(ne_2)\rangle_c$ 用平行且横向分离的两键，$T_n=n^3p_n$，每方向耦合取 $\beta_n(t)=\beta_\chi-t/T_n$。这个 $T_n$ 是热单位，和应力 $T$ 无关。

| 模块 | 输入与输出 | 实现边界 |
|---|---|---|
| 首单态 | [Te1–4](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/temperature/README.md)、[交叉证书 T41](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/particle-vortex-duality/work/crossover/crossing.md)给 $2\Delta<e<\min(4\Delta,11/4)$，同一热单位在固定倍率有 $T_{\lfloor an\rfloor}/T_n\to a^{3-e}$ | 整数证书拆为有限算术与解析尾界。额外荷只取 [Fl11](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/flux/fourth.md) 的谱下界，不能在这里调用其唯一性推论 |
| 固定剂量 | [Do1–5、Do7–9](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/dose/README.md)把局部热标制备、真空减项、真实同温磁律和互离导数传到同一列 | 从粒子涡旋研究中抽取单列版本。保留移动剂量和固定范围。只用局部有限阶公式时不引入全列极限 |
| 质量下界 | [Rh0–7](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/reheat/README.md)、[He1–4](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/heated/README.md)、[Ir2–4、Ir8](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/infrared/README.md)排除固定 $t>0$ 有子列 $n m(\beta_n(t))\to0$ | $m$ 为齐次全格轴向指数率。先取格距极限，再取连续场的大倍率。精确质量幂律 Do6 及流下界 He5 均可留到后面 |
| 质量上界 | [Fl12](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/flux/weaken.md)、[Do3](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/dose/wall.md)及[Te5–7](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/temperature/window.md)在低额外荷存在时给所有有限剂量共用的质量上界 | 在真空中消失的单个荷只需切图的一阶费用。先固定中带与剂量，最后放大剂量。要保留上界常数与剂量无关 |

质量下界建议用一个公共读数串联三个独立文件。设 $H_r,A_S$ 为[两枚磁偶极](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/infrared/line.md#测试与结论)，每条腿在自己的尺度除以当温二点的平方根。$H_r$ 在原点附近作立方平均。用同一 $C(r,S)=\operatorname{Cov}_{\Phi_t}(H_r,A_S)$，将 $\epsilon$ 固定为 $1/16$ 即够。

1. [真实温度行](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/reheat/length.md)在 $mR\le D$ 有增长估计。[长程分隔](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/reheat/screen.md)补 $mR>D$，使每行可先取无限条带。若 $nm\to0$，按[连续轨道两端](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/reheat/orbit.md)，$\Phi_t$ 的每个红外聚点分别共形。注意此处只处理连续轨道的端点，未对 $\Phi_t$ 本身假设共形。
2. [热响应上盖](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/heated/local.md)给每个固定 $r$ 的 $C(r,S)\le C_r S^{-47/16}$。[固定范围增长](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/uniqueness.md#得到可供第二次放大的场)提供分母下盖。内磁词的消去多项式在带外测和不带外测两项中共用。
3. [有界磁恢复与低态](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/infrared/magnetic.md)、[移动首层](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/infrared/line.md)给某个固定 $r$ 和无界二进序列上的 $C(r,S)\ge c_r S^{-45/16}$。必须一次固定 $r$。相邻档用各自首能量调权，禁止预设所有红外场相同。两界矛盾。

将 $t=1$ 的下界通过紧性传给所有充分大整数 $n$，记共同下界为 $c_*>0$。以 $l=\lfloor n/a\rfloor$ 及任意固定整数 $a>1$，令 $q=2a^{3-e(Q)}$，则最终 $\beta_n(q)\le\beta_l(1)$。
于是 $nm(\beta_n(q))$ 的下极限至少为 $a c_*$。这和[低荷时的共同上界](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/uniqueness.md#用有限剂量排除非磁三次正底)矛盾。故每份临界聚点的所有额外荷满足 [$d_\chi\ge6\gamma>3$](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/uniqueness.md#用有限剂量排除非磁三次正底)。这里 $\gamma>1/2$ 取自[多簇估计](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/risk/bands.md)。代入 X1304 交付 U，不需要先证明磁四荷能量至少三。

### 从 U 装配 C

把 $K$ 改记为分离磁核族，$M$ 表矩分布，$W$ 表联合 Wightman 分布。这一段只选一次 $(z,\mu,M,W,K,\Delta)$。建议参考 [Ball.Result 的 assemble](../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Ball/Result.lean#L32)，其中 `assemble` 是文件内的私有定理。可复用单位和重构的做法。原来的首零点检验承担全列收敛和反演两个任务，此处分别使用 U 和 X1081。

1. 给定一只非零实探针 $p$。取
   `(full_limit_iff ν S hν hS p hp).2.2.2.1`，从右向左把单点性送入 `HasFullLimit`，从左向右在任意另一探针上读出单点性。只在本步以后使用有全列前提的碰撞定理。
2. 由 [Collision.exists_unit](../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Unit.lean#L113) 取得同一复场单位、`Input`、格点二点极限和复协方差。沿 [严格上界的收尾](../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Result.lean#L26) 对这份输入用 `h.consequences hg (h.double hg hu)`。保留该 $\Delta<3/4$，避免另取一次无法直接辨认的存在性见证。
3. 令 $c=\sqrt2$，格点单位用 `Collision.adjust`，场律用 `Orbit.change`。在这份新输入上作联合重构，以 [exists_analytic](../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Kernel/Analytic.lean#L60) 取同一矩族的解析核。用 [unit](../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Kernel/Unit.lean#L37) 得互离二点归一。实分量的全分布二点还需证明。对所有实 Schwartz 窗，内部单坐标反射消去异色协方差，坐标互换使两项同色协方差相同，[磁协方差](../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Symmetry.lean)的实部等于两项之和。乘 $c^2=2$ 即得所需系数。
4. 对调整后的同一份输入用 [Ball.nonzero 及 classify](../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Ball/Classify.lean) 和 [unique_exponent](../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Ball/Exponent.lean#L28)。取非零二点、非零截断四点、规定正四窗的严格亏损和竞争单位分类。任意重构的 $k$ 点分布乘同一常数的 $k$ 次方。竞争列的混合矩直接取 `scaling_of_full_limit` 末项 [ClassifiesUnits](../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Definition.lean#L66) 的结论，无须再抽列。

余下的三个几何结论要与这些见证相容。

| 交付 | 证明入口 | 核对点 |
|---|---|---|
| 互离核共形性 | 将已选 $\mu$ 换回探针单位，应用 [X1081](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/equator/global.md)，再按阶数乘回单位。用任意互离窗口测试和连续性读回同一个 $K$ | 所有颜色字均适用。空间正交变换包含反射，反演避开极点 |
| 重叠磁窗的积分公式 | 按[同温去对角](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/reheat/rotation.md)用配对上盖截去近对角，证明 $K$ 乘紧支测试的绝对可积性和积分等式 | 磁窗可重叠或完全相同。互离点的等式本身不能排除接触项 |
| 场律共形性 | 对变换后的向量窗用上两项作换元，逐色展开，证明所有混合矩相等。用矩决定律恢复有限组观测的联合律 | 相似变换的窗乘 $r^{\Delta-3}$，反演的窗乘 $\lvert x\rvert^{2\Delta-6}$。给出变换后的紧支测试及避开极点的条件 |

## 应力张量

给定模型的 $\nu,S$ 及任一满足 C 中收敛、归一化、重构和共形结论的 $(z,\mu,M,W,K,\Delta)$。以下构造只使用这份输入。无需假设已经做完竞争单位分类。先把 $\mu$ 和探针律互相换算。柱曲率界 H 用原格估计，单盒恢复用给定的全列极限和逐聚点恢复。

### 连续插入 T

构造一个正数 $B$，一族磁与应力混合核 $G$ 及一个单应力涂抹泛函 $T$。固定剪切读数 $B$ 的极化取 $A_{12}=A_{21}=1/\sqrt2$，其余分量为零。下节固定模板的剪切极化取 $1/2$，直接读出 $T_{12}$。两者的平方范数相差因子二。

| 要证的结论 | 数学来源及检查点 |
|---|---|
| 四点剪切极限 | [六对点的磁四点量](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/stress/diagonal.md#模板和四磁腿量)固定用输入的 $K_4$。由 [X627](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/oddgain/fixed.md) 或[单盒与完整 Ward](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/separated/sensor-ward.md)证明 $B>0$。早期稿只给 $B\ge0$ |
| 全部互离混合核 | [磁球空间](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/stress/radial.md)、[每带有限维](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/stress/volume.md)、[多应力](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/stress/multiple.md)。各插入宽度独立趋零，同一 $G$ 延伸给定 $K$。逐项证光滑、置换、混合词反射正、正交相似与反演协变、各张量槽的线性、对称、无迹、守恒 |
| 二点和三点常数 | 在每实分量单位下，$C_T=9\Delta^2/(64\pi^2 B)$，应力和两磁腿的系数为 $-3\Delta/(8\pi)$ 乘 $\delta_{ij}$。用[非零性和 Ward](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/stress/diagonal.md#非零性与-ward)统一有限维旋转、极化和符号 |
| 点裂 | 固定其余互离插入，其中允许已有应力。在被替换的中心取六个面对角方向，每向一对反足自旋，内部指标求和后除以二。半间距 $h$，系数为 $-3\Delta(2h)^{2\Delta-3}/(8\pi B)$。用[同时收敛](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/stress/multiple.md#同时收敛与外测)与紧球上的余项处理次序 |
| 接触与 Ward | [接触延拓](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/stress/diagonal.md#接触延拓)、[分布 Ward](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/pulse/contact.md)、[十个共形生成元的 Ward 等式](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/pairsector/conformal.md)。证明点裂后密度最终可积、积分收敛、互离时读回 $G$、迹在接触处也为零。对称应变的磁窗替换逐分量为 $(\Delta/3-1)(\operatorname{div}v)f-Df[v]$ |

具体地，略去轴 $k$，按升序记另两轴为 $i,j$。设 $s=\pm1$，$u_{ks}=(e_i+s e_j)/\sqrt2$，$A$ 为对称极化。收缩后的点裂读数为
$$
    -\frac{3\Delta}{8\pi B}\frac{(2h)^{2\Delta-3}}{2}
    \sum_{k,s}\left(\frac{\operatorname{tr}A}{3}-A_{kk}+sA_{ij}\right)
    \sum_{\alpha=1}^2\Phi^\alpha(x+hu_{ks})\Phi^\alpha(x-hu_{ks}).
$$
放回格步半径 $R$ 时 $h=\sqrt2\,aR$，每条磁腿自带一个格点乘子。取 $A=I$ 时每项权重均为零，可以先用作归一化检查。

多应力点核只在互离配置要求，各阶导数按相同中心取。单应力的分布式允许任意多个磁窗相互重叠，也允许磁窗碰到应力测试。不要把多应力的重合点乘积计入这一步。仅证明互离点处的散度为零也没有交付 Ward 泛函。

### 固定格点实现 L

在同一构造中保留 $B,G,T$、两个基准、两条因子、两个线性泛函与共同门槛。所有格距列都在这些数据选定以后量化。连续和格点结论分别证明时，要提供辨认这组见证的等式。

1. 将 H 与单盒恢复接入 [T26、T27](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/stress/singlebox.md)，得[三次以上的空带](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/stress/gap.md)。这里的单盒判据与[一圈的三次预测](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/stress/fixed.md)是两件事，原稿中都曾记作 (P)。
2. 对角差 $A_D=\operatorname{diag}(1,-1,0)$，剪切 $A_F=(e_1e_2^\top+e_2e_1^\top)/2$。分别选择充分大但固定的格步半径 $R_c$，$c=D,F$。模板 $U_{R,c}$ 先在格距 $1/R$ 用 $z(1/R)$ 计算上面的点裂读数，再乘 $-R^{-3}$。将这个固定的局部函数放到其它格距上。不得将模板内的磁单位改成当前的 $z(a)$。参考模板 $U_c=U_{R_c,c}$，因子 $w_c(n)$ 最终等于其[反足磁读数](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/stress/meter.md)，小 $n$ 任取正延拓。
3. [同型消元](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/stress/ratio.md)给线性系数 $\lambda_c(X)$，其中 $\lambda_c(U_c)=1$。同一个 $\eta>0$ 控制每个可接受的固定 $X$，常数允许依赖 $X$。
    $$
        n^3m_n(X-\lambda_c(X)U_c)
           +\lvert L_{X,c}(n)-\lambda_c(X)w_c(n)\rvert
                  \le C_X n^{-\eta}.
    $$
    还要证明满足这个余量的系数唯一、充分大的模板系数正，以及 $\lambda_c(U_{R,c})w_c(R)\to1$。$m_n$ 是四倍自由盒中壁预测的绝对一阶，$L_{X,c}$ 的符号见[反足标定](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/stress/meter.md)。
4. 在[移动宽度](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/stress/moving.md)统一三种插入。设 $n=\operatorname{round}(1/a)$，共同因子为 $-a^{-3}/w_c(n)$。

| 宽度选择 | 共同因子所乘的局部量 | 额外条件 |
|---|---|---|
| 固定基准 | $U_c$ | 每型预先固定一份 |
| 增长格步 | $w_c(R)U_{R,c}$ | $R\to\infty,\ aR\to0$ |
| 用首项系数校准 | $U_{R,c}/\lambda_c(U_{R,c})$ | $R$ 最终不低于共同门槛，$aR\to0$。允许有界宽度 |

分离极限量化任意有限个插入、任意允许宽度和固定局部探针、任意有限位置差商列表，在互离紧集上一致收敛。每个插入及两种极化都可独立选择。单应力极限允许任意重叠的紧支磁窗，返回连续构造的同一个泛函。每个格上差商除以真实物理步长 $a$。

### 常数定标

[S1–2](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-stress/unit.md)以实测慢变因子的校准为起点。再用[真格应力](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/copy/stress.md)、[无散速度](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/copy/ward.md)、[一致消元](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/stress/moving.md#模板的一致比较)及[对偶估计](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/stress/dual.md)。对某一立方型，把原格应力的对应读数乘 $-R^{-3}$ 记作 $X_R$，令 $c_R=\lambda_c(X_R)$。需分别交付

$$
   \sup_{R\le S\le 2R}|c_S-c_R|w_c(R)\le C h_R^\epsilon,\qquad
   c_Rw_c(R)\to1,\qquad \sum_j h_{2^j}^\epsilon<\infty .
$$

第一式来自相邻格长比较。第二式由两种无散速度分别检测，保证 $c_R$ 最终严格正。对 $\log c_R$ 按二进段求和并用段内上盖，得 $c_R\to c_\infty\in(0,\infty)$，所以 $w_c(n)\to l_c=c_\infty^{-1}$。这里只推出收敛，未给 $w_c$ 的收敛速度。

保留最初的实测因子及其反足读数等式。只在格点插入公式中把因子换成常数，重新核对分离极限和单应力接触。展开每个张量槽为对角和剪切的有限和，每项分母的改动给比值 $w_c(n)/l_c\to1$。增长格步还乘 $l_c/w_c(R)\to1$。这些比值不依赖格点位置，故相同论证适用于差商。对接触项先按极化拆分测试。给定基准后两个常数由极限唯一性确定。

### 同 Ising III 对照时的边界

| 目标 | XY 研究依据 | 建议位置 |
|---|---|---|
| 真流 $J$ 与 $C_J$ | [原格键流](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/oddgain/current.md)、[真通量](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/oddgain/fixed.md)、[共用的一荷空间](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/stress/onlycurrent.md)。$C_J=1/(16\pi^2 B_J)$ | 与热表及应力的对称性共用。角流和应力的键差模板各自定标 |
| 守恒初级分类 | [X793](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/oddgain/physical.md)在完整物理空间中，自旋一只有角流，自旋二只有真应力，自旋至少三无整数自旋守恒初级 | 独立强结论。T 的存在性与每个初级的分类分别验收 |
| 应力生成与实时间 | [X728](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/pairsector/double.md)给磁空间的 $O(2)$ 不变部及双锥不变代数。[X866](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/pairsector/linear.md)给紧支涂抹的一次能量界和留有因果余量的局部酉实现 | 实时间问题单列。$O(2)$ 不变部不能改成全部带荷空间 |
| 最小格点模板 | [一圈两个反足读数](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/stress/meter.md)取最近邻键差及四个面的对角差平均。S1–2 后剩各自的 $\lambda_c(X)>0$。原双镜逐项定号有[反例](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/ising-iii/transfer.md) | 低优先级，见[格点应力研究](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-stress/README.md)。不能把 L 的固定大模板写成指定的 $3\times3\times3$ 模板 |
| 三应力结构 | T 的混合核含互离 $\langle TTT\rangle$。Ising 扩展另有[三点重构](https://github.com/TheorySwampland/three-dimensional-ising--lean/blob/e60b95c7253eac7b63706e7ba3d01dd8aefd43ad/research/stress-tensor-lean/output/StressTensor/IsingIII/TTT/Main.lean#L17) | 自由标量与 Majorana 结构的分解需要另有 XY 证明，不阻塞磁场和应力主线 |

## 从 Ising 复用的入口

[Ising I、II、III 的起点](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/input/README.md)给出了三组原始题目。下表按解答仓 [e60b95c7](https://github.com/TheorySwampland/three-dimensional-ising--lean/blob/e60b95c7253eac7b63706e7ba3d01dd8aefd43ad/research/unique-cft-lean/output/UniqueCFT/Model/UniqueLimit.lean) 的源码定位。先确认当前 Lake 固定的版本是否已经提供一般类型，再决定直接应用还是把证明拆成与模型无关的引理。

| 分工 | Ising 声明 | XY 的替换 |
|---|---|---|
| 非高斯重构和标量单位 | [CommonUnits](https://github.com/TheorySwampland/three-dimensional-ising--lean/blob/e60b95c7253eac7b63706e7ba3d01dd8aefd43ad/research/ising-i-lean/output/IsingI/CommonUnits.lean#L47)、[Universal](https://github.com/TheorySwampland/three-dimensional-ising--lean/blob/e60b95c7253eac7b63706e7ba3d01dd8aefd43ad/research/ising-i-lean/output/IsingI/Universal.lean#L52) | 优先调用 $O(2)$ 库已有的场和联合重构。每个混合词携带一组 `Fin 2` 标签 |
| 真面熵和取等 | [Law.partition](https://github.com/TheorySwampland/three-dimensional-ising--lean/blob/e60b95c7253eac7b63706e7ba3d01dd8aefd43ad/research/unique-cft-lean/output/UniqueCFT/Entropy/Partition/Sum.lean#L59)、[plane_endpoint](https://github.com/TheorySwampland/three-dimensional-ising--lean/blob/e60b95c7253eac7b63706e7ba3d01dd8aefd43ad/research/unique-cft-lean/output/UniqueCFT/Model/AngularEndpoint.lean#L28) | 有限集合上的切分先单做。连续角的[测量与纯态](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/guard/amplitude.md)及[条带四项切分](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/guard/strip.md)给 XY 的具体输入 |
| 真实步与势配对 | [chart](https://github.com/TheorySwampland/three-dimensional-ising--lean/blob/e60b95c7253eac7b63706e7ba3d01dd8aefd43ad/research/unique-cft-lean/output/UniqueCFT/Model/Report/PolymerChart.lean#L85)、[actual_relative](https://github.com/TheorySwampland/three-dimensional-ising--lean/blob/e60b95c7253eac7b63706e7ba3d01dd8aefd43ad/research/unique-cft-lean/output/UniqueCFT/Model/Report/Spatial/ActualRelative.lean#L28)、[weak_control](https://github.com/TheorySwampland/three-dimensional-ising--lean/blob/e60b95c7253eac7b63706e7ba3d01dd8aefd43ad/research/unique-cft-lean/output/UniqueCFT/Selection/ChartFinal.lean#L18) | XY 按真实记录平均的分隔不保证每种钉扎后的解析估计。保留相对配对目标，另证形式弧的解析代表与真实一步精度 |
| 选择收尾 | [hereditary_cft](https://github.com/TheorySwampland/three-dimensional-ising--lean/blob/e60b95c7253eac7b63706e7ba3d01dd8aefd43ad/research/unique-cft-lean/output/UniqueCFT/Model/HereditaryLimit.lean#L44)、[unique_cft_limit](https://github.com/TheorySwampland/three-dimensional-ising--lean/blob/e60b95c7253eac7b63706e7ba3d01dd8aefd43ad/research/unique-cft-lean/output/UniqueCFT/Model/UniqueLimit.lean#L29) | 利用 X1081 把任务缩到一处晚期首出。由热环排除活动的额外方向，再用 X1304 |
| 应力定标及格点实现 | [calibrated_signed](https://github.com/TheorySwampland/three-dimensional-ising--lean/blob/e60b95c7253eac7b63706e7ba3d01dd8aefd43ad/research/stress-tensor-lean/output/StressTensor/Unit/Calibration.lean#L69)、[realization](https://github.com/TheorySwampland/three-dimensional-ising--lean/blob/e60b95c7253eac7b63706e7ba3d01dd8aefd43ad/research/stress-tensor-lean/output/StressTensor/Construction/Main.lean#L42)、[原定理](https://github.com/TheorySwampland/three-dimensional-ising--lean/blob/e60b95c7253eac7b63706e7ba3d01dd8aefd43ad/research/stress-tensor-lean/output/StressTensor/Comparator/Lattice.lean#L14)及[测量](https://github.com/TheorySwampland/three-dimensional-ising--lean/blob/e60b95c7253eac7b63706e7ba3d01dd8aefd43ad/research/stress-tensor-lean/output/StressTensor/Comparator/Measurement.lean#L16) | 复用先比较实际响应、再固定定标的次序。分别证实六对模板、两种极化的耦合及同一泛函。Ising 原定理的唯一对象是指定模板的正定标常数组 |
| 三点扩展 | [stress_wick_decomposition](https://github.com/TheorySwampland/three-dimensional-ising--lean/blob/e60b95c7253eac7b63706e7ba3d01dd8aefd43ad/research/stress-tensor-lean/output/StressTensor/IsingIII/TTT/Wick/Decomposition.lean#L22) | 将纯应力核满足的运动学假设、两种结构的唯一展开、系数和的 Ward 归一拆开。最后一项要单独核对 XY 上的应力 Ward 输入 |

可用本机 Lean DB 检索 `full_limit_iff`、`competing_moments`、`strict_dimension_and_collisions` 和 `charge_two_power_bound`。查 $O(N)$ 库时在该解答仓用 `lean-find --on`，查 Ising 用 `lean-find`。名称命中后看完整类型、模块、可见性及固定版本。

## 首批分工

下表是后续形式化可以并行处理的数学接口。每行只生产一次，使用方直接引用。已有的二荷与柱估计按[原有分工](ENTRY.md#交付顺序)接续。

| 同期可开工 | 第一份可单独检查的交付 | 后续接入 |
|---|---|---|
| 场律和共形核 | 在固定 $\nu,S$ 下证明三种磁单位换算、单点到全列的推论、从分离到重叠磁窗的引理 | 只接收 U 与逐聚点共形证明。沿用非高斯重构、实分量二点归一和竞争单位分类 |
| 原格估计与二荷 | 保留既有强融合任务。在无 `HasFullLimit` 的输入上单列普通盒和、轴值、真实二荷、单根常数与 H 的尺度定理 | 同时供临界线、变温线及 L 使用 |
| 真面与熵 | 固定几何的密度投影、局部观测的数据处理、有限熵的保护切分、立方单盒残差 | 接 H、自由环、磁记录，产出真面恢复、条带率和物理网 |
| 局部场与应力 | 刚性运动的有限表代数、实时间热隙界、迹范数的零点判据。另由共形磁核实现六向极化、点裂和三点常数 | 前者送入 X1081，后者装配 T。不允许反向导入 |
| 解析选择 | 弱原函数长度引理和离开邻域的反证。另列解析理想与形式弧所需的通用数学 | 接真实步、X1081 及额外荷排除，得 U |
| 温度与红外 | T41 有限证书、同一剂量的换元、两种幂界的矛盾及热环上盖的抽象拼接 | 先按单一 $Q$ 编写，分别接 He4、Ir8 与 Te7 |
| 格点应力 | 证明立方分量和各类宽度的换元，以及实测因子收敛传给插入极限的引理 | 接同型消元与 S1–2。指定一圈的两项正号独立处理 |

## 验收

| 阶段 | 可以关闭该阶段的检查 | 仍须独立处理的事情 |
|---|---|---|
| 逐聚点 | 在任意实现列上得到 X1081 的三项结论。变温版本只取连续伸缩轨道的端点 | 仅凭共形不动性和角势恒定尚不能推出聚点唯一 |
| 选择 | 对同一热单位、同一列和同一对偶极核交叉使用上下界。由 X1304 得出一只非零探针下的单点性，再对任意探针调用全列判据 | 不预设各聚点的磁维数相同，不以磁三次层的重数为前提 |
| 共形磁场 | 对同一组见证核查非退化、非高斯、严格维数界、全混合矩、无对角遗漏的积分公式、共形律和联合重构。竞争单位的结论沿原列成立 | 先固定输入自由态，不能只验证一次独立选出的态 |
| 应力 | 连续与格点构造读回同一个磁四点核、应力范数和单插入 Ward 泛函。常数替换前后都核对每种允许宽度、分离差商与重叠接触 | 不要求实测因子与常数最终相等，也不要求额外收敛速率 |
| 总装 | 从临界自由态存在性和原始场开始，先取得共形磁极限，再将这份极限直接代入应力构造。逐一消去临界态、全列极限、柱界、单盒恢复、谱隙、剪切正性等外加假设 | 最小模板、三应力结构分类及热指数推论独立列项 |

每个证明模块按实际依赖导入。用所需的完整类型进行 Lean 检查，并检查实际导入闭包、证明洞和公理。先验收不带全列假设的上游定理，再验收全列后的推论，最后验证从原格模型出发的组合。研究推导、带条件的证明和已经验收的无条件结论分别记录。

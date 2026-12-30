# XY 全格距判据

前五批八项已通过题面端原生验收。

## 三维 XY 磁场与应力

本轮主线按[形式化路线图](../formalization.md)的 U、C、T、L 和总定理推进。**无前提的单点性尚未完成。余下四条定理都已归约到这一件事。** [归约](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/ConformalFieldTheory/Singleton.lean)说明，只要一只非零探针的聚点集是单点，就得到带分类的共形磁极限、常数定标总定理和角流总题所需的磁极限。 固定 `betaChi` 的自由态，不作其它临界阈值的认定。所有格距均取正实数，竞争单位的比值和各阶矩保留原列。中断时的强融合草稿已补完[中介核的对称性](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Fusion/Middle/Symmetry.lean)。

### 核验入口

磁场的目标指纹依次为 `60e3d96fe3c3a55b`、`8df736f1f435d1e8`，常数定标总定理为 `9442d81a1e8e0d2a`。这些值用于最终验收。[新旧重构的转换](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Definition/Compatibility.lean)保留同一份联合分布、Hilbert 空间、定义域和真空，逐字段转换 OS 与 Wightman，并以双向定理转换任意竞争单位的分类。原解答中已有的定义沿用原路径。条件定理与目标指纹的核验分开记录。

### 平静窗与聚点律

[散度谱和中心判据](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Rigid/Special/Axis/Divergence/Result.lean)（`cb07f874ac`）已证。给定临界自由态、原格场和非零实探针，`critical_response` 给出聚点集上的连续非负函数。它在每个聚点律上都有物理散度谱，且零点集恰是 `primaryLaws`。对满足 `Ready` 的同一组参数，`critical_primary` 把宽度 2048 的平静窗中心全部送进这个零点集。[曲率图](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Quiet/Profile/Result.lean)（`9c46476ce0`）适用于其中的每个紧集，图的指数可小于任意预给的正数。

[峰值判据](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Rigid/Special/Peak/Step.lean)已接到[实际中心集](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Rigid/Special/Peak/Centre.lean)和[共同速度界](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Rigid/Special/Peak/Envelope.lean)（`766c7d6ac6`）。已证这个中心集非空且紧。对同一中心律，[网格之间的传递](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Peak/Wall/Width/Intrinsic/Centre.lean)（`10a50cb557`）使圆盘律与射线律适用于任意实现该律的网格。峰值判据还需绝对能级的源表、峰宽所用的物理模型、相邻尺度的交换律和球面源的配对极限。取得这些输入后，`step_of_centres` 将给出 `Measured`，并使每个分离测量在任意固定对数步长上的相邻差平方可和。

* [球面源的旋转](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Quiet/Level/Motion/Result.lean)（`600b0d58bf`）和[外盘制备](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Quiet/Level/Prepare/Result.lean)（`963b3815ba`）给出了[圆周变分](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Quiet/Level/Corner/Source.lean)（`8194c85cfb`）所需的两项输入。`polar_source` 对每个 $T ≥ 1$ 给出球面相对熵的一阶变分。它用于绝对能级估计，还需把纬圈上的短管估计与半球的能量公式接在一起。
* [应力与共形荷](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Network/Eliminate/Origin/Cap/Stress/Result.lean)和[各尺度的应力模板](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Network/Eliminate/Origin/Cap/Stress/Template/Result.lean)（`8f47d0c17b`）已有逐点版本。在单个聚点律 `Q` 上给出 `Scales Q Δ` 及其径向系统，就能构造自旋二应力，再从这个应力得到模板。这两步不再要求全体聚点满足 `Measured`。
* [平面跳跃](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Network/Eliminate/Origin/Cap/Stress/Jump/Result.lean)（`d3371bf642`）把局部 Ward 律和场方程接到穿过标记平面的法向应力通量。[外窗取样](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Network/Eliminate/Origin/Cap/Stress/Window/Result.lean)（`48ab3d629e`）在同一列格距上保留给定的内部读数。对紧支撑、各点分离、支撑落在外侧的表，插入的费用界只依赖模板常数。
* [逐点选半径](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Network/Eliminate/Origin/Cap/Stress/Radius/Sealed.lean)（`01b215be72`）在 `Measured` 下先抽出聚点律，再用该律的伸缩性重标格距。因此 `Origin.Middle` 的外半径和界可以随聚点律而变。[外窗路径](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Network/Eliminate/Origin/Cap/Stress/Traverse.lean)和[中间壁估计](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Network/Eliminate/Origin/Cap/Stress/Middle.lean)（`d3dab2e101`）已完成这一步。在 `Measured` 下，每个聚点律都可取 $0<R<1/4096$ 和有限非负界，且 `Traction.sealed` 给出 `Sealed`。
* [共同能隙](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Network/Height/Transport/Gap.lean)（`0b738ab850`）利用同一场律的物理网等价，将一个网格的紧径向热算子传给其他网格。由此在三以上得到共同的谱隙，允许三本身是特征值。[实空间上的估计](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Network/Height/Transport/Contract.lean)（`28a26f53c0`）把非磁荷底能的下界换成到磁子空间的距离界。[共同半径](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Network/Height/Transport/Probe.lean)（`156002ddcc`）在聚点律已有径向系统、`Measured`、`ThermalInput` 和 `Supplies` 时，同时给出 `Middle` 与幂次严格大于三的 `Hidden`。其中 `Supplies` 要求先固定壳层费用和分离门槛，再在每条递增整数网格上取得同一物理实现的壳层观测与热检验。

* [单律的外侧观测](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Network/Eliminate/Origin/Cap/Stress/View/Observer.lean)（`475c4a2d2d`）允许费用常数随支撑半径增长。在给定伸缩不变的聚点律、径向系统、应力模板与这样的观测时，分离的磁场和应力标记可以各自取极限。[应力守恒](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Network/Eliminate/Origin/Cap/Stress/View/Balance.lean)（`4d27792f37`）与[联合导数](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Network/Eliminate/Origin/Cap/Stress/View/Joint.lean)（`5f15ece6b5`）只用紧集上的共同费用。对[紧支撑速度场](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Network/Eliminate/Origin/Cap/Stress/View/Motion.lean)（`d82ec70029`），应力的剪切功积分等于标记均值沿速度场的方向导数与各标记伸缩项之和。用于径向估计时，还需用同一物理平面上的向量构造该观测。
* [径向估计的共同网格](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Network/Height/Transport/Contour.lean)（`77e6c10832`）要求应力轮廓和热测试共用同一个闭子空间。给定这样的网格、平静窗的测量条件、聚点律上的径向系统和热输入，`eliminate_of_contours` 从共同能隙给出同一半径下的中间尺度估计与指数严格大于三的余项。[轮廓上的微分恒等式](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Rigid/Special/Radial/Contour/System.lean)（`ee5ede2028`）可用刚体平移的插入核。

### 热行与选择

* [旋转估计](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Thermal/Detect/Undisplaced/Turn/Rotated.lean)（`2a6d623d62`）与[局部估计](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Thermal/Detect/Undisplaced/Local/Result.lean)（`f992ad7151`）已接到[相邻网的比较](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Thermal/Detect/Undisplaced/Design.lean)（`c4a30561cb`）。[统一热行平均](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Thermal/Detect/Average/Result.lean)（`e8bfb30bf9`）从已证的扭转界给出 `ShellAverage`，进而为任意格场族及指定的场律集构造满足 `Settled` 的试验设计。由比较所得的 `Settled` 是[热张量的正交协变构造](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Thermal/Reheat/Axis/Scalar/Root/Gaussian/Read/Turn/Result.lean)（`1f3060b313`）的一项前提。[热环输入](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Thermal/Heated/Rigid/Input.lean)（`78260371c3`）另需实际的受热张量、插入数据和两个固定偶极的相对估计。
* [热行响应](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Thermal/Reheat/Axis/Scalar/Root/Gaussian/Work/Response.lean)（`568738ab4b`）把紧支撑无散速度的响应接到同一组 `Plate.Measurements` 与 `Plate.Euclidean`。[热行上的有序词](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Thermal/Reheat/Axis/Surface/Plane/Wick.lean)（`05d49989db`）在共同实现中给出 Wick 配对。还需证明变温下的物理平面运输与两个热偶极的相对估计。
* [变温压强界](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Thermal/Reheat/Axis/Surface/Strip/Pressure/Uniform.lean)（`02a5e58335`）对带内所有逆温同时成立。任给 $ε>0$，充分大的允许宽度 $L$ 上，周期压强至多比体压强大 $ε/L^2$。[热环组装](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Thermal/Reheat/Axis/Scalar/Ambient/Input.lean)（`4114c1bef6`）在插入数据上将 `ThermalInput` 归约到 `SurfaceLaw` 和 `RelativeEstimate`。
* [热行的条件互信息](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Thermal/Reheat/Axis/Surface/Sheet/Result.lean)（`79d2e9929`）对整个温带、所有中心和尺度有共同上界。内组位于半径 $s$ 的盒中，外组在两倍盒外，八倍盒须容纳在样本内。给定的记录集须满足 `Covered 2 1`，并与两组分别不交。
* [横向平均下界](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Speed/Depth/Pinned/Plane/Lower.lean)（`4c52c8079d`）在临界自由态下对整条轴的平移同时成立。[平滑和的大值矩](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Speed/Depth/Pinned/Spike/Moment.lean)（`9638f225db`）所需的 `Sealed` 已归约到 `Measured`。
* [相邻层的势](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Speed/Depth/Chain/Scale/Report/Gain/Carrier/True/Tier/Ascent.lean)（`4a6fd656ca`）在 `Flight`、`Tame` 和两层读数的极限等条件下，把一级误差分成衰减项与平移差项。混用精细和粗略读数时，[三种宽度的试验](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Speed/Depth/Chain/Scale/Report/Gain/Initial/Ladder/Cross/Result.lean)（`9a21f72ccf`）按比率选择估计，避免把母格误差逐子格累加。尚需把校准后的标签及实际量化过程接回 `Flight`。
* [返回映射的互易性](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Relative/Return/Local/Pair/Reduction.lean)（`e956c6f714`）所需的零阶中性关联共形律已经核验。给定 `Measured`，[物理探针的试验](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Relative/Return/Local/Pair/Trial.lean)（`978ca45d5a`）给出统一访问门槛，适用于满足内部读数条件的低能模型和中性增量。[损失一次宽度的响应](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Network/Flow/Loss.lean)（`74db0ba858`）所需的 `Frame.Solvable` 已有[磁场响应构造](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Network/Flow/Measured.lean)（`d3cf81f76e`）。在 `Measured` 下，给定满足保护半径条件的参数和任意大于一的倍率，`Flow.measured` 同时给出可解的参照表和 `PeriodData`。还需使参照表与实际探测器共用所选的坐标。
* [任意格壁的消去](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Speed/Depth/Radial/Magnetic/Word/Wall/Result.lean)（`70740c78a6`）还要求 `Height.Hidden` 中的指数严格大于三。固定磁多项式的估计不能直接用于任意格壁输入。[逐点权重](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Network/Flow/Reserve.lean)（`ac85a3a21a`）取 $B^{-3}e^{-5}$，对每个 $δ>0$ 和充分大的 $B$ 都能覆盖 $B^{-(3+4δ)}$。[逐臂求和](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Network/Flow/Payment.lean)（`7b057a1fdc`）与此权重相容。
* [带符号标记的有限三角展开](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Speed/Depth/Chain/Lookup/Harmonic.lean)（`24d782fe61`）与[去掉中心格的更新](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Speed/Depth/Chain/Lookup/Factor.lean)（`6af9230bda`）在选取格胞宽度前固定系数界。[私有硬币近似](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Layer/Match/Normalize/Coin/Approximation.lean)（`49bebe57ff`）在任意紧盒上同时控制函数值和一阶导数。
* [有限表的选取](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Speed/Depth/Chain/Lookup/Choice.lean)（`a6d13a6240`）先选标记频率，再定量化字母表。局部校准对每个允许的外部律成立。对两份相近的磁行，[场上的收缩](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Speed/Depth/Chain/Lookup/Symmetry/Channel.lean)（`b1386fd4b1`）保留指定的二次收缩率。[共同观测深度](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Speed/Depth/Chain/Lookup/Physical.lean)（`33f87dff06`）控制运行中相邻两步的探测器差值。在 `Measured` 和给定探针等条件下，[平稳模型](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Speed/Depth/Chain/Lookup/Packet.lean)（`68aecc2f9f`）把同一张表用于实际观测、重启极限和低能探测，保留全部充分大的格胞宽度。还需把实零集上的正参照接入比较。
* [区间上的同步选择](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Speed/Depth/Chain/Lookup/Symmetry/Interval/Leg/Synchronize.lean)（`b5a7f2d113`）在给定 `Selected` 时，使实际观测、平稳场和归一化的奇系数在同一列三进尺度上成立。奇系数在整个小区间内等于指定参数。[两层投影测试](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Speed/Depth/Chain/Scale/Report/Gain/Initial/Ladder/Path/Lower.lean)（`51bb831af6`）已能组合出同一条路径上的掩码估计。[校准表的选取](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Speed/Depth/Chain/Scale/Report/Gain/Initial/Ladder/Select.lean)（`7dee18ce1b`）已给出 `Selected`。它使用同一聚点律的共形性、非空的联合极限滤子、内部探针和两个严格正的容差。
* [驻定读数](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Speed/Depth/Chain/Scale/Report/Gain/Joining/Iterate.lean)（`ad634a2d0a`）将初始读数的反射下界和远端乘积上界传过任意多次格胞更新，再传给同一份驻定概率。每次更新保留分隔指数与加性误差。这里仍要为实零集上的磁场构造满足这些估计的初始读数。[混合覆盖](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Speed/Depth/Chain/Scale/Report/Gain/Initial/Trace/Mixed.lean)（`f8e78759d`）分别处理实际链和驻定端，驻定端用字母表上的条件分隔与有限次远端测试控制稀疏历史。
* [驻定概率的能量校准](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Speed/Depth/Chain/Scale/Report/Gain/Joining/Passage/Law.lean)（`d09bd575de`）由完整环带、单点势差和指数矩尾推出。[纯粗读数](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Speed/Depth/Chain/Scale/Report/Gain/Joining/Passage/Sieve.lean)（`51d6cb8bae`）将末档环带上的预测误差恰好写成内外拼接前后的绝对差之和。[逐层修正的极限](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Speed/Depth/Chain/Scale/Report/Gain/Joining/Passage/Update.lean)（`62c5e7ce70`）用有限字串测试传递后验更新，允许相邻层的实际通道不同。还需为同一批正权试验构造有共同矩尾的势和满足误差界的来源。

### 单点性所需的物理读数

* [轴向上界](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Quiet/Level/Read/Axis/Result.lean)（`3907563351`）在同一组球面源上处理圆弧与直线极限。[格点响应极限](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Rigid/Special/Peak/Source/Lattice/Result.lean)（`2382cea5dc`）给出了峰值判据所需的读数形式。还需在同一条格点序列上验证其中的球面对、导数与尾部条件。
* [径向轮廓](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Rigid/Special/Radial/Cluster/Physical.lean)（`e675330762`）的 `contours_at` 将指定半径上的特殊共形荷通量传给带标记的外侧读数。无标记读数上的 `Charged` 仍需证明。
* [单点势差](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Speed/Depth/Chain/Scale/Report/Gain/Joining/Seed/Gradient/Result.lean)（`681af60a9a`）由一族单侧试验、环带估计与衰减条件确定。[两层联合抽样](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Speed/Depth/Chain/Scale/Report/Gain/Joining/Tile/Output.lean)（`f6b2ff33a8`）在细盒有剩余格点时仍保留两个精确边缘律。还需在实际读数上实现整族试验。
* [聚点的选择](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Speed/Depth/Chain/Scale/Cap/Physical/Frame.lean)（`959ef05cb1`）直接使用能量三的不变子空间、真实探测器和共用的磁场表。给定同一聚点的周期检验、解析表、探针识别与逐次回访读数等前提，`Physical.frame` 同时给出全格距收敛和聚点集单点性。[同一磁表的两种用途](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Speed/Depth/Chain/Scale/Cap/Physical/Full.lean)（`8a186bc51e`）已把探针识别与逐次回访读数合并到同一组展开系数上。周期检验和展开系数仍需在同一聚点上构造。

### 温带纪录与临界柱界

[温带二荷历史](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Thermal/Length/Marked/Charge.lean)（`676c8c33`）把普通盒和在一个二进半径的 $1<p<2$ 历史上界，转成轴值与盒密度的比较和真二荷平方根的 $-ρ$ 历史界，其中 $4-p<ρ<3$。温度在闭区间 $[β_χ/2,β_χ]$。共享的 [Scope](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Long/Profile/Scope.lean)（`17e00714`）容许任意固定 $0≤p<3$，原非高斯和增长证明仍用 $11/4$，已回查旧结论。

* [成对纪录](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Thermal/Length/Marked/Series/Loss.lean)（`89e17cee`）在 `Current.BoundedTwist` 下，给定质量窗和末端普通历史，在窗内找到两个普通纪录。两处都有二荷历史，且第二处的二荷平方根与普通二点之比按预定因子下降。允许按两纪录间距指定延迟，二荷包络常数在选择下降因子之前固定。
* [单根归约](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Thermal/Length/Remote/Successful.lean)（`f6950698`）仍以标准柱界为前提。[两种温带幂](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Thermal/Length/Remote/Standard.lean)（`8386b47f`）已消去覆盖、纪录历史和物理标记的额外条件。在整段温带中，对 $1≤r≤R$、$R m(β)≤1$，盒和之比的下幂严格大于三半，上幂严格小于二。合并端的 [Frame](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Thermal/Length/Remote/Frame.lean)（`43fcda1e`）保留每个非单点纤维和试验窗在某一轴上的分离。
* [标准柱曲率](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Current/Twist/Result.lean)（`313ffd03`）已无条件证明。`Current.bounded_twist` 同时控制所有 $R≥1$。`Current.Twist.contact_bounds hν` 在输入的自由态上给出[真二荷相对增长、接触二阶矩、四阶亏损和普通盒和双边幂](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Record/Contact/Criterion.lean)。普通增长的下幂严格大于三半，上幂严格小于二。上述温带定理可直接代入柱界。
* [三尺度时钟](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Current/Field/Time.lean)（`6114c858`）使用[真实场路整窗高矩](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Current/Field/Time/Average.lean)与[停时体积](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Current/Field/Time/Volume.lean)，在同一个普通纪录斜率给出单根估计。[两个标记检验](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Current/Twist/Row/Aperture/Tests.lean)（`a3fc65aa`）先在原格平坦列控制迟返，再用相同的迟返估计给出双桥抑制。由此排除二荷的平坦反例。
* 柱界的独立完整类型调用及两条声明的公理检查已通过。核对 9304 份本仓导入模块，在柱界证明项的 52052 个本仓依赖声明中未见全格距、共形极限、温带增长或温带峰值的反向调用。

### 单盒恢复与应力接续

[二荷接线](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Window/Ramp/Budget/Trial/Wired/Pair.lean)（`b5db18a11`）及[临界态分隔](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Window/Ramp/Shell/Result.lean)（`2d731daf5`）已核编。给定磁场极限，`Recovery.of_nine` 可取 `Shell.nine_free hν`。沿非零磁聚点，[有限磁表](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Strong/Estimate.lean)已给镜盒条件均值的均方逼近。多盒投影的耦合条件见下节。逐聚点角势、热标和真实选择坐标仍待完成。三项应力证明的公开仓结果与待核指纹见[应力记录](stress.md#核验进度)。下文保留阶段记录。

[单盒恢复定义](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Definition/Recovery.lean)（`bd5f8867`）只调整了题面的导入路径。[探针](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Probe.lean)和[生成定理](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Generate.lean)（`85eae451`）已从任意极限律构造单一可数磁探针表，所有阈值避开相应读数的原子。盒内每个光滑磁读数都是该表的可测函数。[反射残差](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Cell.lean)（`c6b7a376`）已由原格盒内条件期望与磁位表预测之间的 $L^1$ 误差控制，保留零测格胞。[磁盒恢复](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Result.lean)（`291e8a3e`）由任意非零磁弱极限和三矩形估计推出。先取格距极限，后增加分箱位数。对每档的所有可测、取值在 $[0,1]$ 的局部读数用相同的格距门槛。

* [任意形状的真角乘积支配](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Window/Ramp/Budget/Density.lean)（`5120281f`）在有限自由盒和全格共用同一常数。有限盒须容纳两侧记录的邻域。若小侧在半径 $4r$ 内且间距至少 $hr$，$0<h≤1$，对数费用至多 $C h^{-3}$。近处用有限能量，远处在间隙中部删边，小侧覆盖原记录，另一侧覆盖切口。[含旧白表的事件界](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Window/Ramp/Budget/Centered.lean)（`c9945a4a`）允许例外事件依赖整个试验。两端相隔至少 $3hr$，小侧在半径 $2r$ 内时，给定中带对数似然的正部积分界 $F\sqrt{P(E)}$，得到条件信息密度正部在 $E$ 上的积分至多 $(C h^{-3}+12+F)\sqrt{P(E)}$。
* [两色保护](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Window/Bridge/Protection/Colour.lean)（`0ba0699b`）对所有有限体积和减弱的半径表给出共用的环宽，两色均无穿越的配置权重至少为配分函数的一半。[短时估计](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Window/Bridge.lean)（`e8d64bee4`）已直接用于原格抽样。
* [高斯副本](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Window/Ramp/Budget/Trial/Replica.lean)（`ecfc2fdef`）以多份独立双位报告逼近每个白标签。固定阶矩先按实际自旋复本换序，公平位消去一次项，二次项给出高斯指数矩。旧磁窗可同时保留，减去同一个常数后的偶次矩界也保留原常数。
* [九矩形预测](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Window/Ramp/Shell/Endpoint.lean)的全格替换已由上面的 `Shell.nine_free` 完成。下文平直薄带中的九格分割用于控制几何熵，二者的任务不同。

### 分隔区域与原格观测

* 在任一非零磁场聚点上，[共同耦合](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Block/Coupling.lean)（`2dc2fce76`）使每个场测试沿原列依测度收敛，可直接用于[单盒投影](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Strong.lean)与[分离矩形的联合投影](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Block/Union.lean)。若开集的补分成两个不交闭集，则[分隔域上的条件独立](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Separation.lean)（`e5962e34e`）对两侧任意子域成立。
* 对有正宽度的矩形，[边界条件信息](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Separation/Boundary.lean)（`5ff532921`）证明内外在给定边界芽时条件独立。按零测集补全后，双侧芽、各单侧芽和内外两份信息的交相等。对闭包两两分离的有限个矩形区域，若局部角观测取值在 $[0,1]$ 内，且在同一耦合上分别按 $L^1$ 收敛，则[条件乘积分解](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Block/Joint.lean)（`7ee039477`）给出乘积极限在全场下的条件期望，恰为各极限在对应区域的条件期望之积。
* [平面记录](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Plane/Box.lean)（`ad80ec900`）把固定位数的熵收敛接到完整角记录。[平移、反射与条带熵](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Plane/Invariance.lean)（`886f83697`）和[外域衰减](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Loop/Probe/Straight/Side/Exterior.lean)（`23de13a15`）只需临界自由态。[单肩求和](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Loop/Probe/Straight/Side/Prefix.lean)还需要斜率控制。
* [强源球面压强](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Loop/Source/Sphere.lean)从零曲率的点响应展开提取常数项。[半球](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Loop/Source/Hemisphere.lean)保留该常数项，[球帽](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Loop/Source/Cap.lean)把同一余量传给三个半径。点响应估计、球帽与半球的比较及有源纬圈的实际极限尚待证明。
* [热键外部预测上界](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Thermal/Bond/Single/Barrier/Free.lean)（`c3c9e08a5`）只用临界自由态、原格场和非零探针。还需证明记录半径上预测方向的强预紧与单键混合读数的饱和。[平滑磁词的 Ward 估计](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Trace/Source/Local/Chain/Shell/Measured.lean)已接到格点应变。[径向速度界](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Observation/Estimate/Ward/Radial/Point.lean)（`6d13857ef`）已从临界自由态得到。仍须把相邻深度的选择与低能排除接到同一列。

### 平直薄带

**临界九格上界已由[平直薄带](#两次移壁与一次移底)和[方环分割](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Ring/Nine.lean)（`9df5d5ebb`）证得。** 下述反例说明原推导中需要改动的一步。[候选推导](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/secant/corner.md#L31-L33)取中央格 $(0,a)^2$。反向扫描到 $a/2$ 时，东格中的 $(3a/2,a/4)$ 仍在条件内，却在所需的凸角外。因此不能把两个截断误差分别视作非负。这一步影响 [bootstrap 式 (11)](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/selection/bootstrap.md)。

[带权薄带界](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Arm/Slot/Step/Jump/Flat/Envelope.lean)（`d34d933dd`）已经从临界自由态证明。令 $G(r,e)$ 为半宽 $6r/5$、上下各深 $4r$ 的框中，半宽 $r$、高 $e$ 的中央带在给定下半框后对外的条件信息。令 $A(R)$ 为半径不大于 $R$ 的八倍臂费用的上确界，$B_0$ 为半圆盘根增量。写
$$
v(R)=\sup_{0<u\le R}u\int_u^\infty B_0(l)\,dl,\qquad
w(R)=\sup_{n\ge 0}(4/5)^n v(2^n R).
$$
`Envelope.thin` 给出一个共同常数 $C>0$，使所有 $r>0$、$0<e\le r/1000$ 都满足
$$
G(r,e)\le C\left(1+A(8r/5)+w(8r/5)\right)\sqrt{e/r}.
$$
另由 `Envelope.plane`，任给 $\varepsilon>0$，存在 $C_\varepsilon$，使 $A(R)\le C_\varepsilon+\varepsilon w(R)$。此处对臂费用取上确界使用 $w$ 的单调性。

* [双端分解](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Arm/Slot/Step/Jump/Flat/Pairing.lean)把两次单侧扩张与冗余项分开，以[长臂删除](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Arm/Slot/Step/Jump/Flat/Erase/Limit.lean)控制远侧。上、下两张图的[整面余项](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Arm/Slot/Step/Jump/Flat/Infinity.lean)相加为零。
* 单端固定转角后用[两份包含](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Arm/Slot/Step/Jump/Flat/Scale/Pose.lean)夹住窄角。[角度积分](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Arm/Slot/Step/Jump/Flat/Scale/Angle.lean)把远段交给直壁估计，[双位移](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Arm/Slot/Step/Jump/Flat/Scale/Shift.lean)同时移动上截点与读数位置。[合并近远两段](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Arm/Slot/Step/Jump/Flat/Scale/Price.lean)（`2cc39f152`）给出小角平方根。直壁开缝所需的[预读矩形界](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Prior/Result.lean)和[窄口估计](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Arm/Opening/Guard.lean)都已证明。

**早期的统一估计方案。** 下节的平直薄带证明已绕开此方案。[半圆盘预算](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Loop/Variation/Wedge/Growth.lean)现有对数上界。要消去 $w$，一个充分条件是[固定角在一段尺度上的积分估计](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Loop/Variation/Wedge/Span.lean) `Wedge.Span`。该式允许在窗口两端各付一次当地的尾积分，逐档出现的 $w$ 项需要任意小的系数。[可调深度的开缝](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Arm/Slot/Step/Jump/Flat/Force/Depth.lean)（`3479551b1`）把深端余项改为 $2r\int_{Mr}^\infty B_0(l)\,dl$，$M\ge1$ 可预先选定。若取得 `Span`，则[窗口迭代](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Loop/Variation/Wedge/Control.lean)（`d76d7cd63`）与 `Envelope.plane` 给出统一臂费用和 $r^2B_0(r)$ 上界。此条件尚未从原格得到。

[直角的水平力](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Loop/Variation/Wedge/Right/Series.lean)已核验到
$$
 \int_r^{2^n r} F_{90}(u)\,du \le n\bigl(C_\delta+\delta w(2^n r)\bigr)
 \quad(\delta>0).
$$
这里 $F_{90}$ 在两外射线上读。沿中段的竖直力还含 $Q_b(R/2)=\int_0^{R/2}[K_b(l)-p_{b,R}(l)]\,dl$，其中 $K_b$ 是孤立角读数，$p_{b,R}$ 是相隔 $R$ 的两折点之间的读数。[两端削平](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/secant/platform.md)可把 $Q_b$ 转到小角，系数没有严格收缩。另试过平移两只同侧缺口的共同水平线。中缝长度为 $R$ 时，两个孤立角在缝内的总量是 $2c_b-2T_b(R)$，其中 $c_b=\int_0^\infty K_b$、$T_b(R)=\int_R^\infty K_b$。联合凸图的总量上界为 $2c_b$。缝内少的 $2T_b(R)$ 正好抵消两侧补读所得的尾项，仅凭此上界不能取得需要的角矩。

### 两次移壁与一次移底

**临界平直薄带的结论已通过 Lean。** [`Rim.sharp` 和 `Rim.power`](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Rim.lean)（`a8d171631`）从 `IsFreeBoundaryState betaChi ν` 直接得到下述估计。给定半宽比 $1/8\le\kappa<1$，有 $q_0>0$ 和 $K\ge0$，使任意 $r>0$、$0<q\le q_0$ 都有
$$
 \mathfrak G(r,\kappa r,qr)\le Kq(1+|\log q|).
$$
这里 $\mathfrak G$ 是[正方框的中央带费用](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Rim/Definition.lean)，三个参数依次为框半宽、带半宽和带高。任意 $0<\kappa<1$ 和 $\alpha<1$ 都能取到 $Kq^\alpha$ 的上界，常数和门槛可依赖自由态及所选参数。证明用[离散的移壁和移底](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Rim/Move.lean)、[有限盒开缝](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Rim/Wide.lean)、[扩框递推](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Rim/Rule.lean)和[实数吸收](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Rim/Rate.lean)。下文保留纸面推导，程序将连续平均换成了有限网格求和。[变温的共同常数](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Rim/Rate/Alternative.lean)还需在各行给出相应的几何和外部估计。旧九格包含反例仍在，未用旧的逐尺度结论。

#### 固定测试的双侧扩张

长度用格步计，$\langle\cdot\rangle$ 表全部区域共用一次转角和一次格胞平移后的平均。每个放置先在足够大的自由纯盒中作链式分解和纯化，框外包含纯盒内的全部余系。只含有界片的熵先取盒极限再作平均，有限测试端的两倍熵由单点熵求和控制。边线上格点按同一约定分配，零测的放置不影响结果。

取 $Q_r=(-r,r)^2$，以 $D_r,U_r$ 表其下、上半框，$Z_r$ 表它的整个外部。对 $0<h\le r/8$ 记
$$
 E(r,h)=(-r/8,r/8)\times(0,h),\qquad
 \mathsf G(r,h)=\big\langle I(E(r,h):Z_r\mid D_r)\big\rangle .
$$
若局部条件在同样的方框中恰为下半框，测试只占 $E(r,h)$ 的一部分，所读的另一端在框外，就可用 $\mathsf G(r,h)$ 作平均上界。确实，先把框外的额外条件移到读数端，再把测试和远端各自扩大。辅助框的中心及方向可依赖固定的几何参数，格胞平移和转角的共同平均保持不变。

以下 $E=E(r,h)$。由纯性，
$$
 I(E:Z_r\mid D_r)=S(E\mid D_r)+S(E\mid U_r\setminus E).
$$
将外框从 $Q_r$ 扩到 $Q_{2r}$，**固定原先的 $E$**。两项条件熵的下降分别为两份非负条件信息。到达 $Q_{2r}$ 后才把测试扩成 $E(2r,h)$，故
$$
 \begin{aligned}
 \mathsf G(r,h)\le{}&\mathsf G(2r,h)
       +\big\langle I(E:D_{2r}\setminus D_r\mid D_r)\big\rangle\\
     &+\big\langle I(E:U_{2r}\setminus U_r\mid U_r\setminus E)\big\rangle .
 \end{aligned} \tag{R1}
$$
两项差都可从含于原半框的小条件扩到覆盖新半框的大条件，只要沿途始终用同一测试，在扣去测试的一侧始终扣去它。这由链式和非负性逐个放置得到。第二项差转过半周后也在下半框上读，此时测试在下半框中。下文相邻的系统名表示不交并。

#### 同一份条件框中的两种姿态

置 $h=qr$，$0<q\le q_0$。先取 $q_0\le\min(1/8000,1/16)$，以后还要缩小。固定 $t_0=1/256$。取 $-t_0\le t\le t_0$，让分界线成为 $y=tx$，两向的测试分别随框转至线上和线下。另将 $H$ 在 $[r/2,3r/4]$ 上均匀平均。按共同放置的平移旋转不变性，这两次平均不改变 (R1) 两差的各自均值。

从 $|x|<r/2$、$-H<y<tx$ 开始，先移左壁至 $-4r$，后移右壁至 $4r$，最后把底降至 $-4r$。起始框在转过的 $Q_r$ 之内，反向测试整个在起始框中。结束时已含转过的 $Q_{2r}$ 下半框。以 $C$ 为每步开始前已填的整框，$T$ 为新增片。每步两向要付的量分别为
$$
 I(E:T\mid C),\qquad I(E:T\mid C\setminus E).
$$
此后每式中的 $E$ 都取该向的实际位置。

每次移壁把旧壁与活动交线的交点作原点，正横向指向不动壁。第二次可将横轴反向并把 $t$ 改号，格点反射不改平均。局部坐标中
$$
 \begin{aligned}
 C_t&=\{0<x<W,\ -H'<y<tx\},\\
 T_t&=\{-7r/2<x<0,\ -H'<y<tx\}.
 \end{aligned}
$$
两次 $W$ 分别为 $r,9r/2$，$H'=H\pm tr/2$。对非负读数，把变换后 $H'$ 的积分窗放宽到 $[r/3,r]$，保留密度 $4/r$。现在可以固定 $H',W$ 后平均 $t$。取 $q_0$ 充分小，两向都满足 $r/4<x<3r/4$、$|y-tx|\le 2h$。

#### 先补远片再读端尖

令 $\epsilon=q^2$，取尖片 $K_t=T_t\cap(-\epsilon r,\epsilon r)^2$。按链式先加入 $T_t\setminus K_t$，最后才读 $K_t$。正向的末项为
$$
 I(E:K_t\mid C_t(T_t\setminus K_t)).
$$
反向扣去条件里的 $E$。两向用纯性把条件换成 $C_tT_tE$ 以外的全部余系。此时在以旧顶点为中心、沿交线转正的半宽 $r/8$ 的方框内，余系恰为线上一侧。$E$ 在框外，$K_t$ 在线下，法向深度与切向半宽均至多 $2\epsilon r$。故固定 $t$ 后，两向末项各自的角胞平均至多
$$
 \mathsf G(r/8,2\epsilon r). \tag{R2}
$$
若先读尖片，余系还含未填的近邻，局部条件不再是整个半框。

其余新增部分可放大到与 $t$ 无关的同一个远端
$$
 T=\big((-4r,0)\times(-2r,2r)\big)\setminus(-\epsilon r,\epsilon r)^2 .
$$
取 $\Delta=16q\le t_0$。正向有 $E\subset C_{t+\Delta}\setminus C_t$，反向有 $E\subset C_t\setminus C_{t-\Delta}$，因为 $\Delta x\ge 2h$。固定新原点与放置，写 $f(t)=I(C_t:T)$。此函数单增，且
$$
 \begin{aligned}
 I(E:T\mid C_t)&\le f(t+\Delta)-f(t),\\
 I(E:T\mid C_t\setminus E)&\le f(t)-f(t-\Delta).
 \end{aligned}
$$
第二行先写成 $f(t)-I(C_t\setminus E:T)$，再用 $C_{t-\Delta}\subset C_t\setminus E$。现在的平移和转角作用于同一坐标下的整组扇区。各差在 $[-t_0,t_0]$ 积分后只留下长 $\Delta$ 的端区，两次移壁中每一向的非尖片费用至多
$$
 Cq\big\langle I(F:T\mid C_{-2t_0})\big\rangle,\qquad
 F=C_{2t_0}\setminus C_{-2t_0}. \tag{R3}
$$
在斜率变化中，$x=W$ 一侧始终固定。

#### 底边只移一次

两壁已固定后，取 $y'=y+H$，写
$$
 C_H=\{|x|<4r,\ 0<y'<H+tx\},\qquad
 T=\{|x|<4r,\ -5r<y'<0\}.
$$
新增底部含在此 $T$ 中。固定 $t$ 及平移后的原点，取 $f(H)=I(C_H:T)$。正向与反向的测试分别落在 $C_{H+2h}\setminus C_H$ 及 $C_H\setminus C_{H-2h}$。对应的上界为 $f(H+2h)-f(H)$ 及 $f(H)-f(H-2h)$。在原来的 $H$ 窗上平均，单调性把每一向的代价压在
$$
 Cq\big\langle I(C_r\setminus C_{r/3}:T\mid C_{r/3})\big\rangle . \tag{R4}
$$
这里两个下标都指底深参数 $H$。整个扫动区间内顶线离新零线至少 $r/3-4r/256>r/4$。两向都用读数的有限差，底边没有另外的条带率项。

#### 每档只开一条缝

把 (R3) 的 $F$ 从右向左分档。当前档记为 $A$，已读的所有整档并入条件 $C$，仍以 $T$ 为远端。(R4) 只用一档。取 $X=(ATC)^c$，当前档的长度为 $s$。在 $C$ 内选一条折线 $\Gamma$，两端落在 $C$ 与 $X$ 的局部平直分界上。在端点周围半径 $10\rho s$ 内只见这两侧，入射角的正弦至少 $1/2$。取
$$
 \rho=10^{-6},\qquad a=q_0\rho s/8,\qquad \tau=a/100,\qquad
 W_0=\{z\in C:\operatorname{dist}_\infty(z,\Gamma)\le\tau\}.
$$
将 $C\setminus W_0$ 分成靠 $A$ 的 $K_1$ 及靠 $T$ 的 $K_2$。下面四种切法都使 $AK_1$ 与 $TK_2$ 至少隔 $c\tau$，且 $AK_1$ 的直径至多 $100s$。逐放置有
$$
 \begin{aligned}
 I(A:T\mid K_1K_2W_0)
    &\le I(AK_1:TK_2)+I(A:W_0\mid K_1K_2T)\\
    &= I(AK_1:TK_2)+I(A:W_0\mid X).
 \end{aligned} \tag{R5}
$$
确实，记 $K=K_1K_2$。把 $I(A:TW_0\mid K)$ 按两种次序展开，舍去非负的 $I(A:W_0\mid K)$。再将 $I(A:T\mid K)$ 的两份条件分别加到读数端，最后用纯性。

在两个端点处各取半径 $3a$ 的圆片同 $K$ 的交，记为 $Y_1,Y_2$，合称 $Y$。$W_0$ 中距任一端点小于 $a$ 的部分为 $U$，余下为 $L$。只在 $Y$ 作一次真角秩一测量，$I_Y$ 表按实际结果平均的互信息。把该经典记录附在 $W_0$ 一端，先读记录，再依次读 $L,U$。由记录的信息至多为测量前 $Y$ 的信息，得
$$
 \begin{aligned}
 I(A:W_0\mid X)
 &\le I(A:Y\mid X)+I_Y(A:W_0\mid X)\\
 &\le I(A:Y\mid X)+I_Y(L:XA)+I_Y(U:AT(K\setminus Y)).
 \end{aligned} \tag{R6}
$$
读 $L$ 时把条件 $X$ 放到 $A$ 一端。读 $U$ 时先按同一结果下的条件纯性把 $XL$ 换成 $T(K\setminus Y)$，再把这份条件放到 $A$ 一端。两次读数共用同一份真角记录。

(R5) 第一项与 (R6) 后两项各付 $C(q_0)$。后两项中，$L$ 到 $XA$、$U$ 到 $AT(K\setminus Y)$ 都至少隔 $ca$，且 $L,U$ 的直径至多 $100s$。这里要先把端片中除缝外的条件全收入 $Y$。用[两次记录](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Prior/Square/Reading.lean)的 `Prior.Square.two_readings` 和[预读分块](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Prior/Sheet/Block.lean)的正距上界，形状任意。具体地，取到内端的最大范数距离 $d$，两端相距至少 $5e$ 时，记录 $0<d\le e$ 和 $2e<d\le3e$ 的未读格点。两张截面在 $|t+d-e/2|\le1$、$|t+d-5e/2|\le1$ 中，$t$ 为正格点时间。按边长约 $e/100$ 的小盒展开，零面记录和各截面都只占 $O((1+s/e)^2)$ 格盒。先前记录的真角留在零面。分别取 $e$ 为 $\tau$ 或 $a$ 的固定小倍数。若达不到格点距离门槛，则 $s\le C(q_0)$，用 $2S(A)$ 及格胞平均点数直接付清原档。

剩下的 $I(A:Y\mid X)$ 先读 $Y_1$ 再读 $Y_2$。两端分别给定 $X$ 及 $XY_1$。在各自沿平直边正放的 $Q_{\rho s}$ 中，这份条件恰为整只半框，$A$ 在框外。半径 $3a$ 的端片旋正后仍装在窄测试中，故
$$
 \begin{aligned}
 \big\langle I(A:Y\mid X)\big\rangle
       &\le 2\mathsf G(\rho s,q_0\rho s),\\
 \big\langle I(A:T\mid C)\big\rangle
       &\le C(q_0)+2\mathsf G(\rho s,q_0\rho s).
 \end{aligned} \tag{R7}
$$
每份辅助框在固定角参数、深度及档号后都是确定的刚体放置。第二项的系数始终是二，只有正距费用容许依赖 $q_0$。

#### 四种切法

在 (R3) 置 $t_*=2t_0$。取最小的 $j_*\ge1$ 使 $s_*=W2^{-j_*}\le\epsilon r/8$，则 $\epsilon r/16<s_*\le\epsilon r/8$。以下每个 $K_1$ 都从 $C\setminus W_0$ 中按所写不等式选取，$K_2$ 取其余条件。

* **首档。** 取 $W/2<x<W$，$s=W$，条件顶线为 $y=-t_*x$。从 $(W/4,-t_*W/4)$ 竖直到 $y=-W/32$，再向右至 $(W,-W/32)$。$K_1$ 取 $x>W/4$、$y>-W/32$ 的部分。因为 $H'\ge r/3\ge2W/27$，底部有余量。右端在不动壁上。
* **中档。** 对 $2\le j\le j_*$，取 $s=W2^{-j}$，读 $s<x<2s$。在 $x<2s$ 一侧条件顶线为 $-t_*x$，先读过的 $x>2s$ 一侧为 $t_*x$。从各自顶线沿 $x=s/2$、$x=3s$ 下行，在 $y=-s/16$ 连接。$K_1$ 取 $s/2<x<3s$、$y>-s/16$ 的部分。$x=2s$ 处的顶线跳跃全在两竖段之间，与缝隔开固定比例的 $s$。
* **末档。** 取 $0<x<s_*$，$s=s_*$。从 $(0,-s/16)$ 向右至 $(2s,-s/16)$，再向上接到 $y=t_*x$。$K_1$ 取 $0<x<2s$、$y>-s/16$ 的部分。左壁端点外侧恰在从 $T$ 中扣去的尖片方框内，那里只见 $C,X$。
* **底档。** 在 (R4) 取 $s=r$，沿 $y'=r/8$ 从 $x=-4r$ 直达 $x=4r$，$K_1$ 取其上方的部分。两端在固定的竖壁上，另一端的 $T$ 在 $y'\le0$。

逐一检查正距。横段遇竖壁，竖段遇斜率为 $\pm t_*$ 的直边，故端部的入射角及平直余量有上述共同下界。若 $K_1,K_2$ 中两点的连线很短且穿过折线，至少一端距折线不大于线段长。若只穿过端部延长线，则竖段端部用仿射顶边、横段端部用竖壁，至少一端距折线不大于线段长的两倍。于是 $K_1,K_2$ 相距至少 $\tau/2$。$A$ 到 $K_2,\Gamma,T$ 均有固定比例的 $s$。侧档的 $T$ 在 $x\le0$，首档和中档的 $K_1$ 离左壁有余量，末档由扣掉的方框保证同样的间距。底档直接用缝到底边的距离。这样 (R7) 可逐档使用。

#### 第一次吸收的起点

把 (R2) 至 (R7) 代回 (R1)，两向合计四次移壁、两次移底，得到
$$
 \begin{aligned}
 \mathsf G(r,qr)
   \le{}&\mathsf G(2r,qr)+4\mathsf G(r/8,2q^2r)\\
     &+Cq\sum_s\big[C(q_0)+2\mathsf G(\rho s,q_0\rho s)\big].
 \end{aligned} \tag{R8}
$$
求和按各档的实际重数计，$q^2r/16<s\le9r/2$，每个二进档只有固定数目的项。式外的 $C$ 只计斜率窗、深度窗及上述数值几何。以下 $C$ 与 $q_0,q$ 及参考格长无关，$C(q_0)$ 可以依赖 $q_0$。

先固定 $R>0$，取
$$
 \omega(t)=\min(t^{1/8},t^{-1/8}),\qquad
 M_R=\sup_{u>0,\ 0<v\le q_0}
       \omega(u/R)v^{-1/4}\mathsf G(u,vu).
$$
取半宽 $3r/20$、上下各深 $r/2$、测试半宽 $r/8$，正好落在上节 $G$ 的比例中。用[条件框的单调性](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Arm/Slot/Step/Jump/Flat/Straight.lean) `Flat.one_mono` 及[带权薄带界](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Arm/Slot/Step/Jump/Flat/Envelope.lean) `Envelope.thin`，
$$
 \mathsf G(r,h)\le G(r/8,h)=\operatorname{one}(3r/20,r/2,r/8,h)
      \le C\bigl(1+A(r/5)+w(r/5)\bigr)\sqrt{8h/r}.
$$
这里 $8h/r\le 1/1000$。在 `Envelope.plane` 中取 $\varepsilon=1$ 控制 $A$。[半圆盘的对数上盖](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Loop/Variation/Wedge/Growth.lean)由弱半圆盘界给 $v(R)\le C(1+\log(2+R))$。取尾部上确界时，$\log(2+2^jR)\le \log(2+R)+j\log 2$，权 $(4/5)^j$ 保持同一阶。因而 $\mathsf G(u,vu)$ 至多为 $C(1+\log(2+u))\sqrt v$。小框也可用 $\langle 2S(E)\rangle\le C r h$。故每个 $M_R$ 都有限，初值允许依赖 $R$。

#### 收回尖片与侧档

在 (R8) 两边乘以 $\omega(r/R)q^{-1/4}$。对任意 $u>0$ 有
$$
 \omega(r/R)\le\omega(u/R)
      \max\big((r/u)^{1/8},(u/r)^{1/8}\big).
$$
第一项的相对高度是 $q/2$，故至多 $2^{-1/8}M_R$。尖片的相对高度是 $16q^2\le q_0$，四项合计至多 $Cq^{1/4}M_R$。正距项合计至多 $C(q_0)q^{3/4}(1+|\log q|)$。缝端合计至多
$$
 Cq^{3/4}q_0^{1/4}M_R
   \sum_s\max\big((r/(\rho s))^{1/8},((\rho s)/r)^{1/8}\big)
       \le Cq^{1/2}q_0^{1/4}M_R .
$$
这里按几何级数求和，最小档只损失 $C(q^2)^{-1/8}$。选定 $q_0$ 使 $2^{-1/8}+Cq_0^{1/4}+Cq_0^{3/4}<1$。取上确界并将右边的 $M_R$ 项吸收到左边，得到 $M_R\le C(q_0)$ 对所有 $R$ 一致。令 $R=r$，得
$$
 \mathsf G(r,h)\le C(h/r)^{1/4},\qquad 0<h\le q_0r. \tag{R9}
$$

#### 固定宽口的三次扩框

把测试改为 $|x|<\kappa r$、$0<y<h$，记相应平均为 $\mathsf G_\kappa$。先取 $1/8\le\kappa<1$。例如 $\kappa=5/6$ 时，初始两壁取在 $\pm19r/20$，$t_0$ 和 $H$ 窗不动。取 $q_0$ 充分小，旋转后的起始框仍在 $Q_r$ 中，测试离两旧顶点的水平距离至少 $r/10$。用 $\Delta=64q\le t_0$，尖片的局部框半宽改为 $r/32$，相对高度为 $64q^2$。此时 $W\le4.95r$，首档底缝仍有固定余量。一般 $\kappa$ 可把起始壁放在 $\pm(1+\kappa)r/2$，先缩小斜率窗，再按肩宽选定 $\Delta/q$ 和尖片框与 $r$ 的比，最后缩小 $q$ 的门槛。常数可以依赖 $\kappa$。

只对同一份实际测试按 (R1) 扩三次外框，依次从 $Q_r$ 到 $Q_{2r}$、$Q_{4r}$ 和 $Q_{8r}$。这三次都固定原来的宽度和高度。在半宽 $u=2^jr$ 上记 $q_j=h/u$。测试只占当前宽口的一部分，两向包含仍成立。按 (R8) 付尖片和各档时，尖片用 $\mathsf G(c_\kappa u,2q_j^2u)$，档端用 $\mathsf G(\rho s,q_0\rho s)$。这两种测试都取原窄口，$2q_j^2/c_\kappa\le q_0$，故由 (R9) 每次扩框的新增费用至多
$$
 C_\kappa\bigl[\sqrt{q_j}+q_j(1+|\log q_j|)\bigr].
$$
到 $Q_{8r}$ 时，原测试已落入 $E(8r,h)$，外端直接由 $\mathsf G(8r,h)$ 支付。相加便得固定宽口的 (R9)。三次扩框只用了原窄口的初值。

#### 沿同一高度重投两次

固定开口比例，写 $F(q)=\sup_{r>0}\mathsf G_\kappa(r,qr)$。此时可在 (R1) 第一项把测试放大到下一个框的同一比例。按 (R8) 求和，档端由 (R9) 一致有界，尖片放大到同一 $\kappa$。对充分小的 $q$ 有
$$
 F(q)\le F(q/2)+4F(C_\kappa q^2)+C_\kappa q(1+|\log q|).
$$
取门槛使 $C_\kappa q^2$ 已进入 (R9) 的适用范围。按 $q,q/2,\ldots$ 迭代，余下的 $F(q/2^j)$ 由 (R9) 趋零。先对尖片用四分之一次幂，求和得 $F(q)\le C_\kappa\sqrt q$。再以此式估各级尖片，费用成为 $O_\kappa(q/2^j)$。其余项用 $\sum_{j\ge0}2^{-j}(1+j)<\infty$。故
$$
 F(q)\le C_\kappa q(1+|\log q|)
          \le C_{\kappa,\nu} q^\nu,\qquad 0<\nu<1. \tag{R10}
$$
当 $0<\kappa<1/8$ 时用窄口放大测试即得同一结论。后续需要一份严格大于二分之一的幂，可取 $\nu=3/4$。

#### 只用外框定性极限的启动

这里另给出 (R9) 的启动，可用于同样具有测后正距分离的各个温度行。只需单点熵共同上界、(R7) 所用的测后分离、反射平移旋转的平均及每一行自己的定性极限
$$
 \lim_{L\to\infty}
  \big\langle I(E:Q_L^c\mid D_L)\big\rangle=0
   \qquad (E=E(r,h)\text{ 固定}).
 \tag{R11}
$$
这里 $L$ 只增大两侧条件。由[无限宽和无限深的消尾](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Arm/Slot/Step/Jump/Flat/Infinity.lean)，先令深度、再令宽度趋于无穷，极限是零。两变量的费用分别不增，故取同一 $L$ 足够。该引理只要条带熵、外部衰减、反射及对数型半圆盘粗界。后一界可由[半圆盘的原格平均](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Loop/Radial/Average.lean)在同一行的预读分离下获得。各行在 (R11) 中不需要共同的收敛速度。

在 $D_r$ 中以 $x=\pm r/2$ 和 $y=-r/2$ 作一条开向顶边的折线。两端到 $E$ 和 $Q_r^c$ 都有固定正余量。按 (R7)，令 $A_0(r)=\mathsf G(r,q_0r)$，得到
$$
 \mathsf G(r,qr)\le A_0(r)\le C(q_0)+2A_0(\rho r)\qquad(0<q\le q_0).
$$
因 $2\rho^{1/16}<1$，迭代至半径不大于一，再用单点上盖，有 $A_0(r)\le C'(q_0)(1+r)^{1/16}$。

回看 (R2)。在把尖片扩大成一只窄口之前，还可按原尖片的面积直接上盖读数。它的两边均为 $O(q^2 r)$，故每笔费用至多
$$
 \min\{Cq^4 r^2,C(q_0)(1+r)^{1/16}\}
 \le C'(q_0)q^{1/4}(1+r)^{47/256}.
$$
最后一步取第一项的 $1/16$ 次幂乘第二项的 $15/16$ 次幂。对 (R8) 中其余档的 $\mathsf G$ 先用 $A_0$，总费用至多 $C(q_0)q(1+|\log q|)(1+r)^{1/16}$。

现在在 (R1) 保留同一份实际测试到任意大的 $Q_{2^jr}$。每档移壁、移底只需当前测试的包含，故可把上述估计逐次用于 $r_j=2^jr$ 和 $q_j=2^{-j}q$。由 (R11)，
$$
 \mathsf G(r,qr)\le C(q_0)\sum_{j\ge0}q_j^{1/4}(1+r_j)^{47/256}
    \le C'(q_0)q^{1/4}(1+r)^{47/256}.
$$
这里 $47/256<1/5<1/4$。在 (R8) 的吸收中把 $\omega$ 的指数换成 $1/5$，初值仍有限。第一次放大的系数改为 $2^{-1/20}$，四只尖片仍只付 $C q_0^{1/4}M_R$，其余缝端至多 $Cq^{3/4-2/5}q_0^{1/4}M_R$。选 $q_0$ 足够小，仍可吸收。于是 (R9)、(R10)、(W1) 至 (W4) 在这些共同条件下有共同常数。这里 (W3) 中关于 $s_*$ 的比较另用本行的条带率界，(W4) 只指原格估计。

#### 两肩有余量的原格薄带

**已核编。** [实际薄带](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Shoulder/Actual.lean)的 `Shoulder.Actual.bound` 给出下述估计。沿用[两端光滑的薄带](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/secant/rim.md)的框和共同放置。此处只取两肩导数为 Lipschitz 的情形。令 $R>0$，$Q=(-2R,2R)\times(-8R,8R)$，$g$ 为 $(-2R,2R)$ 上的 Borel 函数，$|g|\le R/2$。在 $R\le |x|<2R$ 的每一段上，$g$ 各自为 $C^1$，满足
$$
 |g'(x)|\le K,\qquad |g'(x)-g'(x')|\le K |x-x'|/R
$$
其中 $x,x'$ 在同一段。中央不要求连续，在 $\pm R$ 处也允许跳跃。写
$$
 \begin{aligned}
 T&=\{(x,y):|x|<R,\ |y-g(x)|<hR\},\\
 D&=(Q\cap\{y<g(x)\})\setminus T,\qquad Z=Q^c .
 \end{aligned}
$$
$Z$ 计入全部纯化。固定 $0<\nu<1$，取 (R10) 的这一指数。以下沿用 (R1) 至 (R7) 的原格纯盒及共同放置。下文给出 $h_*(K,\nu)>0$ 和 $C_{K,\nu}$，使所有 $0<h\le h_*(K,\nu)$、所有 $R>0$ 及上述 $g$ 都有
$$
 \big\langle I(T:Z\mid D)\big\rangle\le C_{K,\nu}h^{\nu/32}. \tag{W1}
$$
例如 $\nu=3/4$ 给 $3/128$。这里保留一份趋零的原格费用，用于固定几何的端部截断。此为共同放置后的平均界，常数与格步及中央图的起伏次数无关。以下固定 $\nu$ 后省去常数下标中的 $\nu$。

#### 在两侧都保留原来的条件

令 $f(x)=g(x)-hR$ 于 $|x|<R$，在两肩上仍取 $g$，$E=T$ 为中央厚 $2hR$ 的真测试。对含 $E$ 的矩形 $P$，写
$$
 D_P=P\cap\{y<f(x)\},\qquad U_P=P\setminus(D_P E),\qquad
 \mathcal J(P)=\big\langle I(E:P^c\mid D_P)\big\rangle .
$$
故 $D_Q=D$，$U_Q$ 在中央是 $y>g(x)+hR$，两肩是 $y>g(x)$。两种姿态下测试都固定。由 $S(E\mid D_P)+S(E\mid U_P)$ 的表示，$P\subset P'$ 时有
$$
 \mathcal J(P)-\mathcal J(P')
   =\big\langle I(E:D_{P'}\setminus D_P\mid D_P)\big\rangle
    +\big\langle I(E:U_{P'}\setminus U_P\mid U_P)\big\rangle .
$$
每一侧的增量都可沿嵌套条件求和。读下侧时，以 $f$ 为顶，测试在线上。读上侧时把纵轴倒转，在 $|x|<R$ 用 $-g(x)+hR$ 作顶，其余处取 $-g(x)$。此时从顶下方的整片条件中扣去 $E$，其余部分恰是原上侧。两向的完整顶图都只在两肩受导数限制。

先用 $P_R=(-3R/2,3R/2)\times(-4R,4R)$ 代替 $Q$，因而只须估 $\mathcal J(P_R)$。从 $|x|=7R/4$ 起把两肩接到水平线零。具体地，沿向外方向取长 $c_K R$ 的小段，若始高为 $b$、始斜率为 $p$，以段内相对坐标 $z\in[0,1]$ 取 $b+p c_KR z(1-z)^2$。末端高度仍是 $b$，斜率变成零。再在长 $R/2$ 的一段取 $b(1-3z^2+2z^3)$，随后恒为零。取 $c_K\le1/8$ 充分小，整个延伸的绝对高度至多 $R$，两肩的斜率至多 $C_K$，导数的 Lipschitz 常数至多 $C_K/R$。原条件在 $P_R$ 内未动。

取 $L=2^nR$，$n\ge0$，$P_L$ 用同样比例。每个旧壁的两侧都有长至少 $c_K L$ 的余量。第一次移壁在真肩中，以后移壁都在水平区。在每个 $P_L$ 中保留同一份 $E$。当 $L$ 充分大时，$P_L$ 内的测试与真图偏离零线的全部区域都在 $|x|<3R,\ |y|<2R$。在 $P_L$ 内取同心方框 $Q_L^*=(-L,L)^2$，上下两只中央测试为 $B^\pm=\{(x,y): |x|<L/8,\ 0<\pm y<2R\}$，记 $D_L^*,U_L^*$ 为两只半框。对 $L>24R$，先把方框外条件移入远端。框内的给定片包含 $D_L^*\setminus B^-$，多出的部分连同 $E$ 都在 $B^-\cup B^+$ 内，可在测试端一并读出。故
$$
 \mathcal J(P_L)\le\big\langle I(B^- B^+:(Q_L^*)^c\mid D_L^*\setminus B^-)\big\rangle
 \le 2\mathsf G(L,2R).
$$
先读下带时以纯性把条件换成 $U_L^*$，再读上带时条件已是 $D_L^*$。由 (R9) 得到 $\mathcal J(P_L)\to0$。于是只需逐档估计 $\mathcal J(P_L)-\mathcal J(P_{2L})$，无穷外框的余项已在原格上消失。

#### 移底的平均与移壁的平均

在一档上记 $q=2hR/L$，取 $0<u<\epsilon/100$、$4q\le u$。以读下侧的姿态为例，将剖面、测试及新旧外框一起竖移 $\sigma L$，在 $0\le\sigma\le u$ 平均。对每个 $\sigma$，有
$$
 -8L+\sigma L<-5L<-4L+\sigma L .
$$
先把底移到 $-5L$，再移左右两壁，最后移底到 $-8L+\sigma L$。另一姿态先翻转再照样作正向竖移。每个姿态只分解它自己的条件增量。共同刚移不改格胞平均，故两向不必共用同一条中间底线。

两次移底都可按 (R4) 付 $Cq$。这里另用一份固定长度比例的平均，以免付 $q/u$。固定 $\sigma$，设当前底为 $b$，新底为 $b'<b$。将整份比较再向下平移 $vL$，$0\le v\le1/4$，但在上界里统一把旧条件截到固定的 $y>b$。所删条件和新读数都放到同一横宽的 $b'-L/4<y<b$ 中，记为 $P$。设 $l(x)$ 为这次移动前的顶线，$B_z$ 为当前横宽内 $b<y<l(x)+zL$ 的部分。$E$ 随顶线同时下移。以 $p(z)=I(B_z:P)$ 计，两向分别用 $p(-v+2q)-p(-v)$ 与 $p(-v)-p(-v-2q)$。把 $v$ 平均后只付
$$
 Cq\big\langle I(B_{2q}\setminus B_{-1/4-2q}:P\mid B_{-1/4-2q})\big\rangle .
$$
顶层同固定底边之间仍隔固定比例的 $L$。在条件深处横开一条直缝，两端落在竖壁上，按 (R4) 的底档和 (R7) 付常数。端片只用 (R10) 的固定小比例。顶线在中段如何跳动都不影响这一刀。

移左壁时以旧壁为 $x=0$，不动壁为 $x=W$，两次横宽依次为 $3L,9L/2$。右壁反向取横轴。仍写 $f$ 为这次姿态下尚未竖移的顶图，在反向已经按上段换过图。旧条件框及新增区为
$$
 \begin{aligned}
 C_\sigma&=\{0<x<W,\ -5L<y<f(x)+\sigma L\},\\
 T_\sigma&=\{-3L/2<x<0,\ -5L<y<f(x)+\sigma L\}.
 \end{aligned}
$$
真测试 $E_\sigma$ 距旧壁至少 $L/2$。以 $(0,f(0))$ 为中心留半宽 $\epsilon L$ 的方片，记它与 $T_\sigma$ 的交为 $K_\sigma$。先读 $T_\sigma\setminus K_\sigma$，再读 $K_\sigma$。先读的部分可扩到固定端
$$
 P=\{-2L<x<0,\ |y|<6L,\ \max(|x|,|y-f(0)|)\ge\epsilon L\}.
$$
令 $p(z)=I(C_z:P)$。在正向，$E_\sigma\subset C_{\sigma+2q}\setminus C_\sigma$。在反向，$E_\sigma\subset C_\sigma\setminus C_{\sigma-2q}$。于是两向第一笔分别由 $p(\sigma+2q)-p(\sigma)$ 和 $p(\sigma)-p(\sigma-2q)$ 支付。固定旧壁坐标及共同放置作这次竖扫，再按 $\sigma$ 平均，两端合计的上盖只须
$$
 C\frac q u\big\langle I(F:P\mid C_{-2q})\big\rangle,\qquad
 F=C_{u+2q}\setminus C_{-2q}.
$$
这里用的是整张图的竖向平移。每个横坐标上的包层都成立，所需斜率界只在靠壁的余量上使用。

#### 绕开中央的折线

取 $b_*=f(0)-\epsilon L/3$，$\ell=c_K\epsilon L$，$c_K$ 取得足够小。自 $(0,b_*)$ 走至 $(\ell,b_*)$，下行至 $(\ell,-2L)$，再横穿至 $(W,-2L)$。前腿与条件顶线相距至少 $\epsilon L/8$，因为 $K\ell+2qL\le\epsilon L/8$ 可由选常数保证。竖段的上端以下都在条件内。末腿只用 $|f|\le L$ 的净空。第一端距 $P$ 至少为固定倍数的 $\epsilon L$，末端在固定右壁，两端各有 $c_K\epsilon L$ 的直壁余量。

取半宽 $\tau=c'_K q_0\epsilon L$ 的缝，$c'_K$ 先按两端余量取小。去掉缝以后，靠 $F$ 的条件取 $x<\ell$ 时 $y>b_*$ 及 $x>\ell$ 时 $y>-2L$ 的部分。其余条件在另一侧。$x<\ell$ 时测试端及所配条件均在扣去的小方片的高度内，$x\ge\ell$ 时与 $P$ 隔开至少 $\ell$。跨缝的两份区域相隔至少 $c_K\tau$，端部给定的边仍是直竖壁。两端各用半宽 $c_K\epsilon L$ 的窄框，按 (R5) 至 (R7) 先测同一份真角，再展开缝的中段和端部。两份端片各付 $O_K(1)$。其余正距项的内端直径为 $O(L)$，未测及测后合付 $C_K\epsilon^{-2}$。若 $\epsilon L$ 小于格步门槛，则 $L\le C_K/\epsilon$，按格胞平均面积直接用 $2S(F)$ 也只付 $C_K\epsilon^{-2}$。所以每份移壁在尖片以前的费用至多
$$
 C_K\,q/(u\epsilon^2).
$$

最后读 $K_\sigma$。令 $Y=(C_\sigma T_\sigma E_\sigma)^c$。无论先前的条件是否已扣去 $E_\sigma$，纯化后末项都是 $I(K_\sigma:E_\sigma\mid Y)$。在旧壁与顶图相交处的小框内，$Y$ 是真图上侧的全部，$K_\sigma$ 在其下，$E_\sigma$ 远在框外。这里必须先把小方片以外的新增片填到条件中。

#### 先在仿射肩上求和

若两个旧壁的交点附近各有长 $c_KL$ 的仿射段，在交点处顺着直线取半宽 $c'_K L$ 的小方框。尖片旋正后横向半宽和高度均至多 $2\epsilon L$。条件恰占一只半框，故按 (R10) 只付 $C_K\epsilon^\nu$。取
$$
 \epsilon=q^{1/4},\qquad u=\epsilon/200.
$$
$q$ 充分小时有 $4q\le u$，于是每档的两向合计至多
$$
 C_K\left(q+\frac{q}{u\epsilon^2}+\epsilon^\nu\right)
       \le C_K q^{\nu/4}.
$$
这里 $q$ 按 $2^{-n}$ 下降，尖片和各档系数全为固定倍数。对 $n$ 求和并消去大框余项，得到两端仿射时的 $C_K h^{\nu/4}$。

后面要在小矩形内使用这条估计，写清其可用比例。取横向单位 $l$。中央测试区间长在 $[c l,C l]$ 内，左右各接长至少 $c l$ 的仿射段，两段斜率绝对值至多 $K'$。在中央给出有界 Borel 下图 $b(x)$，测试从该图起始，厚度至多 $p l$，只给定下图以下的整片。上、下净空各至少 $c l$，框宽及框高至多 $C l$。这些比例 $c,C$ 在应用前固定。取上图以上为给定时同样成立，翻转即可。测试厚度可以随 $x$ 变动，在链式中把测试补到等厚即可。若欲将一些额外条件保留在框外，连同原远端一起扩大到整个框外作上盖。

具体取两段仿射余量的中点作第一对旧壁，上下边各向内收一份固定比例的小余量。这样费用只能增加。先在两个旧壁外照原斜率延长一小段，再用固定长度比例接平。新片均在旧框外，延长高度和接平费用只看 $c,C,K'$。第一只放大框取足够大的固定倍数，使整个接平段离它的新壁至少一段固定比例余量。若竖向所需常数较大，在选定第一只放大框时一并给足高度。在初框内，先在实际下侧与实际上侧各用自身最小净空的一小部分作移底平均，再把两底移到固定的深处。这样初次移壁的缝可在全部顶线以下作水平长段。初次移壁的分界到中央测试、底线及另一壁的余量仍各为正比的 $l$。以后作二倍扩框，测试和绝对厚度都固定。因此，只要 $0<p\le p_*(c,C,K',\nu)$，给定一侧后对整个框外的平均信息至多
$$
 C_{c,C,K',\nu}\,p^{\nu/4}.
$$
这一步只要求交线在两个肩段上仿射。段外的 Borel 高度只受框的净空限制。

#### 弯肩处用两列仿射段夹住尖片

回到一般的两肩。逐档移壁仍只留下尖片末项。取交线为局部横轴方向的图，旧壁为 $x=0$，交点为 $(0,\varphi(0))$，$\varphi(x)=f(x)+\sigma L$。取
$$
 d=\sqrt\epsilon L,\qquad d_j=2^{-j}d,\qquad p_j=d-d_j,\qquad j\ge0 .
$$
于是 $p_0=0$，$p_{j+1}-p_j=d_j/2$。在 $|x|\le d$ 内有 $|\varphi'|\le C_K$、$\operatorname{Lip}(\varphi')\le C_K/L$。整个区间离 $E_\sigma$ 有固定比例的 $L$。尖片满足 $|x|\le\epsilon L$ 且 $|y-\varphi(x)|\le C_K\epsilon L$。

对每个 $\lambda\in\{-1,1\}$，在 $x=\lambda p_j$ 处取
$$
 f_\pm(\lambda p_j)=\varphi(\lambda p_j)\pm M d_j^2/L .
$$
在相邻节点间分别作仿射插值，得到上图 $f_+$ 和下图 $f_-$。坐标零只用一个节点。真图与它的线性插值的差至多 $C_Kd_j^2/L$，两端的校正量均至少为 $M d_j^2/(4L)$。先选 $M=M(K)$ 足够大，则两图在每段上夹住真图，在中央的两段上还夹住 $K_\sigma$。在 $p_j<|x|<p_{j+1}$ 上
$$
 0\le f_+(x)-f_-(x)\le 2M d_j^2/L,\qquad
 |f_\pm'(x)|\le C_K+2M d_j/L .
$$
因此两列折线有共同的斜率上盖，在 $\pm d$ 处回到真图。这里只用真图在交点周围的导数模。

在 $|x|<d$ 取上下各深 $B_Kd$ 的局部框，以 $\varphi(0)$ 为中心高度，$B_K$ 先取充分大。令 $B$ 为两图之间的整层。若给定下侧，取该框内 $f_-$ 以下为 $Y_0$，给定上侧时取 $f_+$ 以上为 $Y_0$。记 $Y_{\rm out}$ 为框外原来给定的部分，$Y_{\rm in}$ 为框内给定。这里 $Y_0\subset Y_{\rm in}$，$K_\sigma\cup(Y_{\rm in}\setminus Y_0)\subset B$。因此
$$
 \begin{aligned}
 I(K_\sigma:E_\sigma\mid Y)
 &\le I(K_\sigma(Y_{\rm in}\setminus Y_0):E_\sigma\mid Y_0Y_{\rm out})\\
 &\le I(B:E_\sigma Y_{\rm out}\mid Y_0).
 \end{aligned}
$$
第一步把从条件中删去的部分同尖片一起放到测试端，第二步才将外部条件并入远端。若在这一步把真图同一条切线的整份差层扫到框边，测试就没有两片仿射余量。

#### 中央两段合读

写 $J_0=(-p_1,p_1)$，两条外串取
$$
 J_j^+=(p_j,p_{j+1}),\qquad J_j^-=(-p_{j+1},-p_j),\qquad j\ge1 .
$$
先读 $J_0$ 上两线之间的整层，零点处允许折转。零点两侧同属这第一份中央测试。此后按 $j=1,2,\ldots$ 逐档先右后左。记 $B_i$ 为其中一份，$B_{<i}$ 为依此顺序读过的全部层。写 $V=E_\sigma Y_{\rm out}$。这一顺序给
$$
 I(B_{\le i}:V\mid Y_0)-I(B_{<i}:V\mid Y_0)
        = I(B_i:V\mid Y_0 B_{<i}).
$$
以下以给定下侧说明。

* 第一步中央长度为 $d$。左右各向外借 $J_1^\pm$ 靠中央的一段，长取 $d/8$。两肩都未读，所以两肩的条件顶线均为 $f_-$。$J_0$ 内的两段合为一份中央测试，中央折点不充当端部。
* 读 $J_j^\pm$ 时，以 $d_j$ 为横向单位，该段长 $d_j/2$。向内借紧邻仿射段中贴住本段的 $d_j/8$，向外也借 $d_j/8$。$j=1$ 时内肩来自已读中央的同侧半段，以后来自前一档。内肩已经整层读满，故此处条件顶线为 $f_+$。外肩尚未读，条件顶线仍为 $f_-$。另一串的已读片不进入该框。
* 若原条件在上侧，已读肩用 $f_-$ 以上，未读肩用 $f_+$ 以上。可倒转纵向再作相同计算。每一步只把本次子框外的既有条件移到远端，框内的已读肩原样保留。

记本次子框为 $P_i$，取 $H_i=(Y_0 B_{<i})\cap P_i$。真远端 $V$ 在所有子框外，故
$$
 I(B_i:V\mid Y_0 B_{<i})
   \le I\bigl(B_i:V((Y_0 B_{<i})\setminus H_i)\mid H_i\bigr)
   \le I(B_i:P_i^c\mid H_i).
$$
在这一步的子框中，内肩、外肩分别沿上面指明的那一根斜线。只在当前中央段上以 $f_-$ 为底图，反向则取 $f_+$ 为顶图。内外余量的底图可各按已读状态变动。

以当前段上一只节点的高度为中心，子框的上下深度可取 $B'_K d_j$，首步取 $j=0$。由斜率界与厚度界可先选定 $B'_K$ 留出固定比例的净空，再取 $B_K$ 容下所有子框。最后缩小 $\epsilon$ 的门槛，使 $B_K\sqrt\epsilon L$ 落在旧顶点的真实余量内。在各子框中，测试与两侧仿射余量的长度比、上下净空及斜率上盖都落在上一段的同一组参数内。将中央层厚度补至 $2M d_j^2/L$，相对高度至多 $2M d_j/L$。此处允许真测试与两肩的条件顶线有跳跃。

#### 端部和外框分别求和

先只读到有限档。在固定格距下，其余两尾用两倍单点熵及平移平均点数作上界，从 $j=N$ 起至多为 $C_K\sum_{j\ge N} d_j^3/L$，随 $N$ 趋于无穷消失。由仿射肩的估计，中央一次、外面每档两次，故
$$
 \begin{aligned}
 \big\langle I(K_\sigma:E_\sigma\mid Y)\big\rangle
    &\le C_K\sum_{j\ge0}(d_j/L)^{\nu/4}\\
    &\le C_K\epsilon^{\nu/8}.
 \end{aligned}
$$
固定 $\sigma$ 时每份子框的放置只依已定几何，故所有均值都取在同一格胞和转角上。代入 $u=\epsilon/200$、$\epsilon=q^{1/4}$，一档外框增加的总费用至多
$$
 C_K\left(q+\frac q{u\epsilon^2}+\epsilon^{\nu/8}\right)
         \le C_K q^{\nu/32}.
$$
先按 $K$ 固定接平比例、仿射子框比例及 $M$，再按这些比例和固定的 $\nu$ 选取 (R10) 的高度门槛和缝的半宽系数。选 $h_*$ 使首档 $q=2h$ 满足竖扫余量及尖片条件，并使 $2M\sqrt\epsilon$ 在仿射肩估计的统一小高度范围内。以后 $q=2^{1-n}h$，同一套常数逐档适用。对 $n$ 作几何求和即得 (W1)。

测试中任意部分可以先并入条件，也可以舍去。若框外要另给一份条件，就把它连同真正的远端一起读，再舍去第一笔。两项放宽都只用链式。此处所得幂次适用于上述充分薄的原格带，中央只需可测和有界，两肩的导数模在这一步取线性上盖。

#### 中央格与任意邻格

**(W2) 与下节两条矩形增量已通过 Lean。** [`Ring.nine`](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Ring/Nine.lean) 与 [`Ring.Nine.apply`、`Ring.short`、`Ring.long`](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Ring.lean)（`9df5d5ebb`）以临界自由态为物理输入。九格允许任意八邻格取舍、固定范围内的长宽比和共同刚体放置。这里核验的是信息上界。两份截断根增量各自同无限角作差的符号仍无原稿所称的包含关系支持。

(R7) 还可直接用来读九格中的条件信息。取中央格 $A=(-m/2,m/2)^2$，$C$ 是其余八格中**任意一组完整方格**的并，$T$ 是九格外的整个纯化，$X$ 为其余格。则
$$
                  \langle I(A:T\mid C)\rangle\le C_* .
 \tag{W2}
$$
这条估计保留了原九格的测试。证明不需要在行扫时把条件放进无限角。

在 $C$ 内沿 $\max(|x|,|y|)=m$ 留一圈窄缝，只取落入 $C$ 的部分。把剩下的 $C$ 按在圈内或圈外分成 $K_1,K_2$。缝与九格内所有分界的交点都在直边中部，距每个格角至少 $m/2$。圈的四个折点也在各自角格内部。故缝只有固定数目的端点，每处都是 $C$ 与 $X$ 的直边横截。在同一格对称约定下，若分界在两只已给格之间，就让缝连续通过。

取端部小片半径及缝宽分别为 $3a,\tau$，尺度 $s=m$，同 (R5) 至 (R7)。同时测量全部端片。读 $Y_j$ 时，其余已测端片都在该端的小框外，故测前的 $I(A:Y\mid X)$ 按端点数乘 (R9) 付费。测后只需把全部端部合为 $U$，剩余缝合为 $L$。两笔正距估计只用各自的直径和间隔。若方圈在 $C$ 中没有端点，记录为空，整条缝直接用正距估计。若缝为空，第一项已经足够。微小 $m$ 另由单点上界支付。

同证适用于宽高比在固定正紧区间的全同矩形格，只须用两个方向各自边长为坐标刻度，正距和直径仍按真实格步计算。若九格外另有给定条件，将它并到 $T$，仍有 (W2)。

#### 矩形的长度增量

令 $S(w,l)$ 为共同平均的矩形熵，$s(w)$ 仍为条带率。三只同宽 $w$ 的对齐矩形沿长度方向相接，中央长 $l$，两端长 $h,T$。将 $T$ 送到无穷，给定中央后两端的平均条件信息由凹性趋于
$$
        S(w,l+h)-S(w,l)-h s(w)\ge0.
$$
当 $l\ge m$、$h=m$、$w\ge m$ 时，取 $k=\lceil w/m\rceil$。将新加的 $m\times w$ 矩形等分成 $k$ 个宽 $w/k$、长 $m$ 的矩形，依次读入。每一步以当前片为中央格，先前条件在九格内是若干整格。沿长度方向旧片至少有一格深，另一端的长 $T$ 矩形只在九格之外。因 $m/2\le w/k\le m$，每项由 (W2) 一致上盖。故
$$
 0\le S(w,l+m)-S(w,l)-m s(w)\le C w/m .
$$
任意固定正比例的三矩形用同一切缝。减去 $m s_*$ 时另用[条带率](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/guard/strip.md)的 $s_*-s(w)\le C/w$。这给[共同尺度代价](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/modular/mean.md)式 (1) 中的矩形和两种邻格界，$V_j$ 可取常数。长边沿 $[m/2,m]$ 的割线再给同一比例下的上斜率界。

对任意 $l\ge w>0$、$h>0$，还有
$$
 0\le S(w,l+h)-S(w,l)-h s(w)
       \le C(1+\log(1+h/w)).
 \tag{W3}
$$
将中央矩形放在 $-l<x<0$、$|y|<w/2$，固定远端在 $x<-l$。把测试放大到下列块的并，覆盖原长 $h$ 即停。

* 首块为 $0<x<8w$、$|y|<4w$。在中央矩形内 $x=-w/2$ 处纵切。右半边与首块的并直径 $O(w)$，缝的两端远离两只读数。左半边允许任意长。由 (R7)、(R9) 得费用 $O(1)$。
* 取 $r=w,2w,4w,\ldots$，在 $8r<h$ 时读 $8r<x<16r$、$|y|<8r$。已读整块留在条件中。在 $x=6r$ 处纵切，此处条件恰有 $|y|<4r$ 的截面。缝两侧的平直余量、上下端点与读数的距离都有固定正比例的 $r$。右段和当档的并直径 $O(r)$。故每档也只付 $O(1)$。

所加各块都在 $x>0$，与原条件和远端不交。整组放大一次后才作链式，各档的上界均与左端长度无关。因此送 $T\to\infty$ 得 (W3)。由[同高长条比较](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/armmotion/reach.md)的式 (2)，同样控制直臂在长度已达直径后的增长。这不需圆盘根增量的逐尺度最优上界。

#### 正距极限与直臂端点

[正距矩形](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/cofinal/rectangle.md)式 (4) 中第一项本身是一份对齐三矩形的条件信息。短边和间隔的比例在固定正紧区间时，直接在中央一刀，按 (R7) 付常数。第二项是正距普通信息。两项的和除以平移次数，仍得到对增厚量的 Lipschitz 界。这里不从两个分别估计的面积或周长项作差。

在[曲边正距传递](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/cofinal/arc.md)中用 $\theta=\nu/32$。对有限个非退化角与 $C^{1,1}$ 弧组成的固定图册，用 (W1) 替换该文式 (2)，局部厚度 $d$ 的费用为 $O(d^\theta)$。若图高或框深是横宽的不同固定倍数，就在 (W1) 的仿射段证明中取相应的固定比例，弯肩的子框仍在共同正余量内。有限次局部图变动保持两肩的共同导数模，故总边界误差仍为 $O(d^\theta)$。端部开缝处，对每个**固定**弧长坐标先有相同的均角界。网格平移平均后，交点求和按弧长投影换元，由网宽的倒数乘弧长积分上盖，再用 Fubini。故端片半径 $s$ 的费用至多 $C_{\rm grid}s^\theta$。固定横截好集和端片后，测后两笔仍由[细管估计](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/guard/line.md)趋零。只在控制边界连续性和删缝时使用这份幂。所得极限识别及[对偶](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/cofinal/exact.md)用的是误差消失。

沿用[直臂接点](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/selection/contact.md)的记号，令 $c_R(v,w)$ 为盘及正反两臂的平均条件信息。左臂长 $vR$ 时，在离端点的角距与 $d$ 同阶的一小段上，局部框尺度为 $c d R$，真厚度至多 $C R\min(vd,d^2)$。两侧余量分别是已读管边和原盘，斜率及按局部单位计的二阶界一致。每个二进档只用固定数目的框。逐档代入 (W1)，得
$$
 \begin{aligned}
 0\le c_R(v,w)&\lesssim
       \sum_{j\ge0}\min(v,2^{-j})^\theta
       \lesssim v^\theta(1+|\log v|),\\
 0\le c_R(v,w)-\langle I(A_\lambda:B_\lambda\mid D_R)\rangle
       &\lesssim \lambda^\theta .
 \end{aligned} \tag{W4}
$$
第一行取充分小的 $v$，$w$ 任意。第二行先读两端的截短片，再向相切点逐档补入。仅用靠端时的 $O(Rd^2)$，故允许任意有限的 $v,w$。每次先在固定格长上用单点界删掉两端最后的尾片，再由几何级数求和。送 $w\to\infty$，第一行给 $E_v$ 在零处的共同模量。

固定 $\lambda$，沿直径开缝时两只端片只需 (W1) 的 $O_\lambda(s^\theta)$。先送格距，再送缝宽，随后令 $s\downarrow0$。切后四份普通互信息按上段识别，再以 (W4) 去掉 $\lambda$。由 (W3) 及凹性，$w\ge1$ 时
$$
 E_w\lesssim1+\log(1+w),\qquad
 0\le E_v-c_R(v,w)\lesssim(v/w)(1+\log(1+w)),
$$
其中 $E_v$ 取半径 $R$、长度 $vR$ 的读数。于是在每份临界磁场实现列上，[有限臂的极限](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/selection/contact.md)式 (7) 仍成立。零端用 (W4)，紧正区间用凹性，移动半径用同一列的磁场换元。按[切缝的四项差](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/cofinal/cut.md)和[条件信息的两向传递](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/cofinal/conditional.md)，同一方法也可用于固定正距的两处变动。此处恢复的是极限和连续性。式 (W4) 本身不包含逐角根增量的定量结论。

[直臂零端](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Contact/Unit.lean)已经核编。对任意 $0<\alpha<1/32$，`Contact.power` 给出 $0\le v\le 1$ 时一致于全部实时间的 $E_v\le K v^\alpha$，也包括 $v=1$。[端部开缝](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Contact/Slit.lean)的 `slit`、`exact_fine`、`exact_coarse` 都只需临界自由态。[极限表](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Contact/Table.lean)仍需切开后普通信息的正距识别。

### 改在平静窗比较

**以下记录替代路线的候选证明和已核步骤。** 先把原来对所有聚点要求的物理比较限制到势变化很小的窗口。若能在这些窗口认出聚点和势值，就可用[实际尺度上两次访问的比较](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/equator/global.md)排除固定高度的下降，再回到任意聚点。这个思路不证明九格原包含。

| 环节 | 所用输入 | 所需结论 |
| --- | --- | --- |
| 启动 | [条带率](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/guard/strip.md)第一行、[圆盘上界](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/cofinal/bound.md)、真实有隙记录 | 直臂信号有线性前缀积分，指数加权后有限 |
| 删去小角 | 单肩、公共顶弧和同一个直臂信号 | 在时间平均下把丢失的直臂费用吸回保留项 |
| 比较相邻开角 | 上一项、[双半径变分](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/modular/angle.md)、[四步词](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/selection/pulse.md)的物理输入 | 迟发下界的误差可和。候选推导见 (C')、(J) |
| 恢复平静窗 | 相邻开角比较、两半径回路、物理有隙极限 | 沿每个平静序列读出同一磁场的绝对势值和取等。正在核对两端帽的抵消及实际读数 |
| 回到全列 | 单个固定角的前缀上盖、平静窗的识别、实际格场平方和 | 全部聚点不动且同势。后续还要用热环排除不同的同势聚点 |

#### 时间平均与短臂

沿用[圆盘和直臂](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/modular/sweep.md)及[多边形比较](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/action/polygon.md)。以 $t=\log r$ 计时，记 $X=r(s_*-s(2r))$、$Y=\int_0^{\pi/2}J_\infty(r,\theta)\,d\theta$，$E_v$ 为相对长度 $v$ 的直臂费用。记
$$
 R_\eta(v,t)=\int_0^\eta (J_\infty-J_v)(r,\theta)\,d\theta,\quad
 R=R_{\pi/2},\quad E_v(t)=\int_0^v R(u,t)\,du,\quad F_v=E_v/v .
$$
$0\le R\le Y$ 且 $R$ 随 $v$ 不增。由 $D_*'=\pi(Y-X)$、$0\le X\le C$ 和 $D_*\le C$，有 $\int_0^T Y\le C'(1+T)$。负半轴用单点界 $Y(t)\lesssim e^{2t}$。取 $0<\alpha<1/64$，记 $\bar f=K_\alpha*f$，$K_\alpha(s)=\alpha e^{-\alpha |s|}/2$。于是每处 $\bar Y$ 有限。对非负 $f$，
$$
 e^{-\alpha|h|}\bar f(t)\le\bar f(t+h)\le e^{\alpha|h|}\bar f(t).
$$
特别地，长度 $\ell=\log 2$ 的积分 $\int_x^{x+\ell}f$ 经同一平均后至少是 $\ell e^{-\alpha\ell}\bar f$。这是把每个半径区间上的费用移入时间平均所需的下界。

取 $0<p\le 1/384$，再按角输运所需缩小。写 $Z_p=\int\min(\theta^p,1)J_\infty\,d\theta$ 和
$$
 B(t)=\sup_{0<w\le1}w^{1/4}\overline{R(w,\cdot)}(t).
$$
这里 $B\le\bar Y$，并有 $\bar E_v\le(4/3)v^{3/4}B$。以下保留实际出现的臂长，避免把 $\bar E_1$ 换成全轴上确界。

* 在[侧栏估计](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Loop/Probe/Straight/Side/Column/Side.lean)及[费用合并](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Loop/Probe/Straight/Side/Collect.lean)中，设 $N=e^x$，$\rho=Nb^{3/4}/10000$。侧栏的两次接触只用半径 $N/1000,\rho$ 的 $E_2$，系数为 $O(b^{1/4})$。不含接触的侧栏费用另乘 $b^{-1/8}$。底栏付 $O(b^{1/3})$，终端按凹性只用半径 $2N$ 的 $O(b^{2/3})E_8$。由 $E_a\le aE_1$（$a\ge1$），移时后最小半径的这一项至多为 $C b^{1/4-3\alpha/4}\bar E_1$。因此按[单肩式 (2)](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/modular/solo.md)以 $db/b$ 积分，记单肩误差为 $\mathcal U_\lambda$，得到
    $$
    \overline{\mathcal U_\lambda}\lesssim
      \lambda^{1/8}(1+\bar E_1)+
      \overline{\int_{\lambda/128}^{\pi/2}(\lambda/\theta)J_\infty\,d\theta}+
      \overline{\int_0^{\lambda/4}\theta^{1/12}J_\infty\,d\theta}.
    $$
* 在[公共顶弧](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Loop/Probe/Straight/Crown/Reading.lean)中，两次接触取同一个半径 $d=N/(1000n)$，与横向切点无关。保留 $2E_8(\log d)$ 至[切点交换](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Loop/Probe/Straight/Crown/Exchange.lean)结束。于是多边形公共弧的无权费用平均至多为 $C n^{4+2\alpha}(1+\bar E_1)$。这里放宽了幂次，供下步乘 $\eta=n^{-6}$。

在多边形比较的式 (4) 至 (7) 中，一端用 $\overline{\mathcal U_{4\phi}}\lesssim 1+B+n^p\bar Z_p$，另一端保留 $R(l/r,t)$。在 $z<\log q$ 时，$l/e^z\gtrsim n^{-1}(\log q-z)$，故移到时间平均后只付 $C n^{1/4}[1+(\log q-z)^{-1/4}]B$，另乘移时因子。由 $\int_0^L e^{\alpha u}(1+(L-u)^{-1/4})\,du\lesssim_\alpha e^{\alpha L}$，得横向延长项
$$
 \bar G_{n,w}\lesssim_\alpha(nw)^{\alpha-1}n^{1/4}(1+B+\bar Z_p).
$$
取 $n=\lceil Qw^{-8}\rceil$，$Q$ 为足够大的固定整数，$\eta=n^{-6}$。由 $nw\ge n^{7/8}$ 及公共弧估计，式 (10) 给
$$
 \overline{R_\eta(w,\cdot)}\le C_\alpha Q^{-1/2}w^4(1+B+\bar Z_p).
$$
其余角度至多为 $n^{6p}\bar Z_p$。乘 $w^{1/4}$ 取上确界，因 $48p<1/4$，可先固定 $Q$ 吸收 $B$，得到 $B\lesssim 1+\bar Z_p$。这个吸收只在一个观测时刻进行。

对 $0\le m_\epsilon\le1$、$1-m_\epsilon(\theta)\le\epsilon/\theta$，令 $L_\epsilon$ 为把 $E_1$ 的被积函数乘 $1-m_\epsilon$ 后得到的量。按式 (12)，
$$
 L_\epsilon\le E_w+R_\eta(w,\cdot)+(\epsilon/\eta)E_1.
$$
取 $w=\epsilon^{1/50}$，有 $\epsilon/\eta\lesssim_Q\epsilon^{1/25}$。合并得
$$
 \bar L_\epsilon\lesssim\epsilon^{3/200}(1+\bar Z_p).
$$
这一计算没有得到 $B$ 的全时间一致上界。它允许下游用正的角信号 $\bar Z_p$ 支付同一个误差。

#### 角输运的单半径形式

**固定开角的对角原函数已通过 Lean。** [`Time.plane`](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Loop/Time/Plane.lean)（`4ba940640`）对 $0<b\le1/16$ 和任意两个实时间给出下文时间公式在角平均、时间平均以前的积分形式。[证明](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Loop/Time/Diagonal.lean)把区间分成长度至多 $d$ 的小段，每一段轮流动两个半径。若 $P(s)=I_b(e^s,e^s)$，两种错位读数的作功之差由 $e^s[P(s-d)-P(s+d)]$ 控制。$P$ 单调，故区间上的积分误差随 $d$ 趋零。这样无须将二维几乎处处成立的公式限制到对角线。[时间与开角的联合微分](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Loop/Time/Derivative.lean)（`50dec7883`）另在可积上界下成立。

以下继续上述待复核推导。用[双肩半径变分](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/modular/fillet.md)的 $M_b(R,r),G_b(R),W_b(R,r)$。前者是角度从 $0$ 到 $b$ 的均值，后两者分别为径向项和作功。写 $\langle f\rangle_\epsilon=\int_0^1 pu^{p-1}f_{\epsilon u}\,du$，只取相等的两个半径，定义
$$
 H_\epsilon(t)=\langle M_b(e^t,e^t)\rangle_\epsilon,\quad
 \mathcal M(t,x)=\overline{H_{\exp x}}(t),\quad
 \mathcal W_\epsilon(t)=\langle W_b(e^t,e^t)\rangle_\epsilon.
$$
此处幂平均和时间平均是两种不同的积分。[力的粗界](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/modular/pivot.md)和线性前缀上盖给 $|M_b(e^t,e^t)|+W_b(e^t,e^t)\lesssim 1+|t|$，一致于 $0<b\le1/16$。故不需要先知道 $\mathcal M$ 一致有界。按[角变分的式 (3)、(4)、(6)](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/modular/angle.md)，在对角沿两半径同时作变分。对固定角先在有限时间段积分，再乘 $K_\alpha$ 并换序。正部用 $G_b\le2Y$，负部用单肩上界。幂平均的角导数为端点减均值，受同一线性增长式支配。因此
$$
 \partial_t\mathcal M=\pi\overline{\langle G_b\rangle_\epsilon}
                     +2\pi\overline{\mathcal W_\epsilon},\qquad
 A_\epsilon=\partial_x\mathcal M
    =p\,\overline{M_\epsilon-H_\epsilon}\ge0,\qquad \epsilon=e^x .
$$
这里把 $G_b$ 在 $e^t$ 处取值。时间微分也可直接落在核上，离开 $u=t$ 有 $|\partial_t K_\alpha(t-u)|=\alpha K_\alpha(t-u)$。相邻中心的核可互相控制，一阶差商有可积支配。对数角微分用幂积分的上端公式。由支配收敛，两偏导在有限的正开角区间内连续。

令 $q_\epsilon(\theta)=\min((\theta/\epsilon)^p,1)$，$c_\epsilon(\theta)=\min(q_\epsilon(\theta),\epsilon/\theta)$，$Z_\epsilon^{\rm ang}=\int c_\epsilon J_\infty$。上一节的单肩式给
$$
 \overline{\langle\mathcal U_b+\mathcal U_{2b}\rangle_\epsilon}
 \lesssim p\epsilon^{1/8}(1+\bar E_1)
        +(p+\epsilon^{1/12})\overline{Z_\epsilon^{\rm ang}} .
$$
确实，远段权的幂平均至多为 $2p(\epsilon/\theta)\min(1,128\theta/\epsilon)^{1+p}$，近段权用 $\theta^{1/12}\mathbf1_{\theta\le\epsilon/2}\le\epsilon^{1/12}c_\epsilon$。因 $D_b\le\mathcal U_b$，角变分式 (6) 允许选一个固定速度 $c>0$，在扣去 $c A_\epsilon$ 后至少留下 $\pi\overline{\mathcal W_\epsilon}$。式 (3) 的主项经过幂平均后权为 $q_\epsilon(2\theta)\ge q_\epsilon(\theta)$。取充分大的固定 $C_0$，再取充分小的 $p,\epsilon_0$，使 $C_0(p+\epsilon_0^{1/12})\le1/2$。保留
$$
 m_\epsilon=q_\epsilon-C_0(p+\epsilon^{1/12})c_\epsilon,\qquad
 P_\epsilon=\int m_\epsilon J_\infty .
$$
则对 $0<\epsilon\le\epsilon_0$ 有 $P_\epsilon\ge Z_p/2$，$1-m_\epsilon\le\epsilon/\theta$，并且
$$
 \partial_t\mathcal M-cA_\epsilon\ge
   \pi(\bar P_\epsilon-\bar X)+\pi\overline{\mathcal W_\epsilon}
   +p\overline{Z_\epsilon^{\rm ang}}-C\epsilon^{1/8}(1+\bar Z_p).
 \tag{A}
$$
这里直接平均单肩不等式，因而没有把有号原始函数的时间导数估成绝对值。

令 $0<v\le1$，$q=\epsilon^{3/200}/v$。只看 $0<w\le v$ 的积分即得 $F_v\le P_\epsilon+L_\epsilon/v$，故
$$
 \bar F_v\le(1+Cq)\bar P_\epsilon+Cq .
$$
在 (A) 中先用 $Z_p\le2P_\epsilon$，再用上式换去 $\bar P_\epsilon$。由于 $\bar X$ 有统一上界，得到
$$
 \partial_t\mathcal M-cA_\epsilon\ge
 \lambda_{\epsilon,v}(\bar F_v-\bar X)
 +\pi\overline{\mathcal W_\epsilon}+p\overline{Z_\epsilon^{\rm ang}}-C' q,\qquad
 \lambda_{\epsilon,v}=\frac{\pi-C_1\epsilon^{1/8}}{1+C_2 q}.
 \tag{B}
$$
缩小 $\epsilon_0$ 后，当 $q\le1$ 时 $\lambda_{\epsilon,v}$ 有严格正的统一下界。这一步保留了 $\bar F_v-\bar X$ 的符号，未要求 $\bar F_v$ 有统一上界。

#### 四步词所需的较弱输入

先记原本想用的下界。对某个 $\gamma>0$ 和与 $v$ 无关的 $C$，
$$
 \liminf_{t\to\infty}(\bar F_v-\bar X)(t)\ge-Cv^\gamma
 \quad(0<v\le v_0).
 \tag{C}
$$
后面实际只在 $\bar Z_p$ 有界的时刻用它，这一点使得每档开缝时的辅助圆盘可以独立取平均。

取 $\epsilon_k=\epsilon_0e^{-16k}$，$v_k=e^{-k/10}$。在整个角带 $\epsilon_{k+1}\le\epsilon\le\epsilon_k$ 上有 $q\lesssim e^{-0.14 k}$。若 (C) 成立，可选不减的 $T_k$，使 $t\ge T_k$ 时 (B) 的负误差不超过
$$
 e_k=C_3(e^{-\gamma k/10}+e^{-0.14 k}).
$$
于是固定角度的下降速率至多为 $e_k$，且在时间 $D\ge16/c$ 内可把对数角从 $\log\epsilon_k$ 降至 $\log\epsilon_{k+1}$，总降幅至多为 $De_k$。这里用的是 $\partial_x\mathcal M\ge0$，故保持同一时刻的角度次序。

#### 平直口的单边估计

**数学候选，待复核。** 下文把 (C) 减弱到 $\bar Z_p(t)\le M_0$ 的时刻，$M_0$ 是大于 $8(1+\sup X)$ 的固定数。在其余时刻直接用 (A)，因为 $\bar P_\epsilon\ge\bar Z_p/2$，误差可由主项吸收。若还须控制 $\bar F_v$，可用 (B) 之前的上界。因此重点是沿 $\bar Z_p(t_i)\le M_0$ 的任意序列，$t_i\to\infty$，令 $N_i=e^{t_i}$，在物理单位下估计平面薄口。

设 $H=\{z<0\}$，$Q_R=(-R,R)\times(0,R)$，$E_h=Q_h$。对 $E\subset P$，以 $P^c$ 表示整个补。在原格的自由纯盒中，记 $J_N(E,P)=I(E:P^c)$，所有长度先乘逆格距 $N$。取盒极限时用
$$
 J_N(E,P)=S(E)+S(P)-S(P\setminus E)
$$
定义这份读数。以下 $\langle\cdot\rangle$ 是同一次转角与格胞平移的平均。每个有限布局先取盒极限，所有等式只涉及有限区域的熵。设 $B_0$ 为充分大的绝对常数，以下仅本段以 $B_0$ 表示数值门槛。我们要证对 $b=R/h\ge B_0$ 及任意 $L\ge R$，
$$
 \limsup_i\langle J_{N_i}(E_h,Q_R)-J_{N_i}(E_h,Q_L)\rangle
 \ \lesssim_\alpha\ (1+M_0)(R^\alpha+R^{-\alpha})b^{-1/20}.
 \tag{D}
$$
$L$ 在取格距极限时固定。常数不依赖 $L$。

**同一外部条件下的平移。** 取
$$
 n=\lfloor b^{1/4}\rfloor,\quad \ell=R/(8n),\quad
 w=R b^{1/32},\quad r_0=R b^{1/8},\quad r_0\le r\le 2r_0,\quad
 s=R^2/(2^{17}r_0),\quad \tau=s/16 .
$$
把 $n$ 片 $E_h$ 放到 $[-R/16,R/16]$ 的等分段中心 $x_j$，记作 $E_j$，并集记 $E_*$。令 $S$ 为圆心 $(0,r)$、半径 $r$ 的盘沿横向平移 $[-w,w]$ 扫出的开集。固定 $D=S^c$ 与 $T=S\setminus Q_{R/2}$。完整的 $Q_{w/2}(x_j)$ 都在 $S$ 内，且 $Q_{R/2}\subset Q_R(x_j)$。于是对以 $x_j$ 为中心的两个框，读数差至多为 $I(E_j:T\mid D)$。在左端作平移平均后，逐点链式公式给
$$
 n\langle J_N(E_h,Q_R)-J_N(E_h,Q_{w/2})\rangle
 \le \langle I(E_*:T\mid D)\rangle+
     \sum_j\langle I(E_j:E_{<j}\mid D)\rangle.
 \tag{E}
$$
具体地，给每一项的第二个读数端添入 $E_{<j}$，先读它，余项再对 $j$ 求和。条件 $D$ 在全部项中相同。

**盘心可以移动。** 对任意 $c\in[-w,w]$，令 $D_c$ 为中心 $(c,r)$ 的同半径盘。$S\setminus D_c$ 分成左右新增臂 $A_c,B_c$。两组测试分别在这两臂中时，放大读数端后用纯性，
$$
 \langle I(\text{左}:\text{右}\mid D)\rangle
 \le \langle I(A_c:B_c\mid D_c)\rangle
 = E_{(w+c)/r}+E_{(w-c)/r}-E_{2w/r}\le E_{2w/r},
$$
右侧在 $\log(Nr)$ 处读。对 (E) 的第 $j\ge2$ 项，取 $c=(x_{j-1}+x_j)/2$。盘在高度 $z$ 的横向半宽至多为 $\sqrt{2rz}$。因 $\ell/2-h\ge\ell/4$ 且 $2rh/\ell^2\le256 b^{-3/8}$，两组测试确在两臂中。移动的是用来判定左右臂的圆盘，$S$ 保持不动。

**只为总项开一次缝。** 在 $Q_{R/2}$ 内，取两条竖线 $x=\pm R/4$ 从底边接到 $z=R/4$，再连上水平顶边。以这条折线的最大范数 $\tau$ 邻域为 $W$。缝内侧矩形去掉 $E_*$ 记作 $K_1$，外侧余部为 $K_2$。在测试端添入 $W$ 后，利用 $I(E_*:T\mid DW)=I(E_*:T\mid K_1K_2)$，得到
$$
 I(E_*:T\mid D)\le I(E_* K_1:T K_2)+I(E_*:W\mid D).
$$
第一项由[矩形分离](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Prior/Result.lean)给 $O(1+R/\tau)$。在两个底端各取高 $2s$、半宽 $2s$ 的半框，扣除 $W$ 记作 $Y_-,Y_+$，合称 $Y$。把 $W$ 在 $z<s$ 的部分记为 $U$，其余记为 $L'$。将 $Y$ 上的真角记录附在测试端，记录本身的费用用未测的量子信息上盖，测后先读 $L'$ 再读 $U$，由纯性得
$$
 I(E_*:W\mid D)
 \le I(E_*:Y\mid D)+I_Y(L':DE_*)+I_Y(U:J).
$$
$J$ 是 $D,W,Y$ 以外的全部未测点，含 $E_*$。$I_Y$ 表示对实际测量结果取平均。$L'$ 在 $[-R/3,R/3]\times[s,R/3]$ 内，与 $D,E_*$ 至少隔 $s/2$。$U$ 的两片各在半宽 $\tau$、高 $s$ 的矩形中，离 $J$ 及另一片至少 $s$。故两笔测后费用合计 $O(1+R/s)$。第一笔未测信息至多为
$$
 I(E_*:Y_+\mid D)+I(E_*Y_+:Y_-\mid D).
$$
切点分别取 $R/8,-R/8$，两侧的水平余量至少为 $R/16$，而 $4rs\le R^2/2^{14}$。两笔各付一次 $E_{2w/r}$。所有矩形分离都在固定几何下先取足够细的格距，缝可以与记录相接。

除以 $n$，(E) 的右边至多为
$$
 C b^{-1/8}+(1+1/n)E_{2w/r}(\log(Nr)).
$$
这里 $1+1/n$ 来自 $n-1$ 个非空的前片读数与两个端点。上界对 $r\in[r_0,2r_0]$ 都成立，左边与 $r$ 无关。在 $dr/r$ 下平均，用臂长单调性把相对长度换成 $2w/r_0$。因 $K_\alpha$ 在长度 $\log2$ 的区间上有正下界，短臂估计与移时公式给出第二项的上盖
$$
 C(1+M_0)(r_0^\alpha+r_0^{-\alpha})(2w/r_0)^{3/4}
 \le C'(1+M_0)(R^\alpha+R^{-\alpha}) b^{-9/128+\alpha/8}.
$$
以 $R'=w/2$ 代替 $R$，保持 $h$ 不变，迭代到首次覆盖 $L$ 即停。第 $j$ 步的 $b_j=R_j/h$ 至少逐次加倍，且 $R_j^\alpha+R_j^{-\alpha}\le(R^\alpha+R^{-\alpha})(b_j/b)^\alpha$。由于 $9/128-9\alpha/8>1/20$，各步上盖可和。原格的中间框读数逐项相消，得到 (D)。

#### 固定比例的矩形

取 $P=J\times(0,H_*)$、$E=I\times(0,d)$，其中 $\overline I\subset J$，$0<d<H_*$。在固定形状下，把所有尺寸再乘 $\rho>0$。记 $Q_L$ 为同中心的大半框。则 (D) 可改为
$$
 \limsup_i\langle J_{N_i}(E,P)-J_{N_i}(E,Q_L)\rangle
 \le C_{P,E}(1+M_0)(\rho^\alpha+\rho^{-\alpha})
 \tag{F}
$$
对足够大的固定 $L$ 成立，常数只取决于放大前的几何和 $\alpha$。

先选固定倍数的 $L_0$，使 $E\subset E_h$ 且 $L_0/h\ge B_0$。从 $Q_{L_0}$ 到 $Q_L$，用条件信息的读数端单调性将 $E$ 放大为 $E_h$，再用 (D)。从 $P$ 到 $Q_{L_0}$ 仍只开一次缝。两竖线取在 $I,J$ 相应端点之间的中点，顶边高度为 $(d+H_*)/2$。取 $\ell_0$ 小于两竖线互距、到 $I$ 及到 $J$ 两端的距离、$H_*-d$ 的十分之一。取 $2s\le\ell_0/B_0$，$\tau=s/16$。两端记录如上。令 $D=Q_{L_0}^c$，则 $I(E:Y_+\mid D)$ 与 $I(EY_+:Y_-\mid D)$ 各自至多为
$$
 J_N(Y_\pm,Q_{\ell_0}(x_\pm))-J_N(Y_\pm,Q_{2L_0}(x_\pm)),
$$
因另一读数端和 $D$ 都在小框外，且 $Q_{L_0}\subset Q_{2L_0}(x_\pm)$。将 $Y_\pm$ 扩为同心的 $E_{2s}$，即可分别应用 (D)。

这次缝的中段未必能放进一只避开 $E$ 的矩形。此处可用下列较粗的测后分离界。若两端间距至少 $5a$，内端直径为 $D_0$，则任意预先测角后，平均互信息至多为 $C(1+D_0/a)^2$，用于足够大的格点距离 $a$。证明沿用[两次记录](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/guard/square.md)的式 (3)、(5)，把有号矩形距离换成到内端的最大范数距离 $u$。两次记录取 $0<u\le a$ 和 $2a<u\le3a$。将第一次记录的经典信息逐片展开，条件仍在零面。两笔纠缠熵各用一张截面 $|t+u-\lambda-a/2|\le1$，$t$ 是正整数时间，$\lambda=0,2a$。每条从 $u\le\lambda$ 到 $u>\lambda+a$ 的路都撞到记录或截面。截面离两端至少 $a/5$，又在一张 Lipschitz 图的单位邻域内。按边长约 $a/100$ 的格盒逐片展开，横向有 $O((1+D_0/a)^2)$ 片，每片只需有界多个竖向格盒。前面已读的子集总在零面和这张图的单位邻域中，故每片可用同一个[预读分块估计](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Prior/Sheet.lean)。本次全部正间距与 $\rho$ 成正比，故测后两项仅付固定常数。

#### 物理半平面的同一份读数

仍在 $\bar Z_p(t_i)\le M_0$ 的一条实现列上。固定一份磁场聚点、自由超滤及物理真空空间 $\mathcal K_0$，记 $\mathcal R(O)$ 为其中开片 $O$ 的代数，$V=\mathcal R(H)$。在 $A\subset B$、$Y\subset B'$ 时写
$$
 c(A,B\mid Y)=\sup_{\Phi:M_k\to Y}[I(\Phi:B)-I(\Phi:A)] .
$$
遍取有限维保幺完全正读数。用上一节的几何，令
$$
 G(P,I,d)=c(V,\mathcal R(P)'\mid \mathcal R(E)).
$$
我们得到
$$
 G(P,I,d)\le C_{P,E}(1+M_0)(\rho^\alpha+\rho^{-\alpha}),\qquad
 \lim_{d\downarrow0}G(P,I,d)=0
 \tag{G}
$$
其中第一式对相似形，第二式固定 $I,J,H_*$。第二式并不把第一式的形状常数视为对 $d$ 一致。

对每个固定 $L$，按 (F) 选一份原格放置，使**整个差**不大于其均值加 $1/i$。按超滤极限转角将物理试验一起转动，格胞相位造成的位移趋零。固定 $\Phi$，按[开区的共同有限输出与强实现](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/pulserow/physical.md)在同一份 $E$ 内取 $\Phi_i$。正项对 $(\overline P)^c$ 用任意紧内强实现，负项用 $Q_L^c$ 上任意收缩列的一次压缩与 $Q_L$ 内的全部紧内算子对易。于是由[有限矩阵的相对熵二次式](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/modular/matrix.md)及数据处理，
$$
 \begin{aligned}
 I(\Phi:\mathcal R((\overline P)^c))-I(\Phi:\mathcal R(Q_L)')
 &\le \lim_{\mathcal U}
  [I_{N_i}(\Phi_i:P^c)-I_{N_i}(\Phi_i:Q_L^c)]\\
 &\le C_{P,E}(1+M_0)(\rho^\alpha+\rho^{-\alpha}).
 \end{aligned}
$$
所引用的物理读数构造只用能带核性、共同实现和一次压缩。这里的格上费用完全由 (F) 供应。令 $L\uparrow\infty$，由楔对偶 $\mathcal R(Q_L)'\downarrow V$。对固定 $\Phi$，负项由单位球弱紧性及同一有界二次式收敛。最后才对 $\Phi$ 求上确界。

把 $P$ 的上、左、右边稍缩为 $P_0$，仍保留相对于 $E$ 的三侧正余量。因 $\overline{P_0}$ 上移充分小的正距离后紧含于 $P$，由[紧集对偶](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/pulserow/convex.md)及强平移，
$\mathcal R(P)'\subset\mathcal R((\overline{P_0})^c)$。这证明 (G) 的上界。为证消失，取固定 $d_0$ 在 $P_0$ 顶边以下，置 $E_d=I\times(0,d)$、$Y=\mathcal R(\{z>0\}\setminus\overline{P_0})$。直缝删除给 $\mathcal R((\overline{P_0})^c)=V\vee Y$。因而
$$
 G(P,I,d)\le c(V,V\vee Y\mid \mathcal R(E_d))
          = c(V,V\vee\mathcal R(E_d)\mid Y).
$$
等号用[对易端的条件对称性](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/fixed/matrix.md)。右端在 $d_0$ 有限。将整个 $V\vee\mathcal R(E_d)$ 下移 $d$ 后压在 $V$ 内，故其单位球随 $d\downarrow0$ 的弱极限点皆在 $V$ 内。按[从同一份有限总量中作差](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/pulserow/opening.md)的式 (2)，右端趋零。

#### 只比较实际用到的光切

[折线缺口对偶](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/pulserow/notch.md)式 (2) 只需 $c(V,\mathcal R(P)'\mid X)<\infty$，开片 $X$ 位于固定比例的 $E$ 内。这已由 (G) 得到。其后用该文的相对闭性和倾斜极限，取得连续次二次剖面的光面对偶及[同向增量单调性](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/screening/rail.md)式 (3)。此步在比较负背景之前完成。

记 $U_h=\mathcal F(\Gamma_-(h))$，$U_0=V$。若 $P$ 及其反射 $P^-$ 分别在 $\Gamma_+(h)$、$\Gamma_-(h)$ 内，则反演 $(q,v)\mapsto(-q,-v)$ 给 $P\subset\Gamma_+(-h)$。置 $g=|h|$，则 $P\subset\Gamma_+(g)$，$U_g\subset\mathcal R(P)'$。取 $g_M=\min(g,M)$，在同向增量式中用背景 $-g_M,0$，增量 $g_M$，得
$$
 c(U_{-g_M},V\mid \mathcal R(E))\le
 c(V,U_{g_M}\mid \mathcal R(E))\le G(P,I,d).
$$
对实际使用的至多线性增长的 Lipschitz 剖面，有 $\Gamma_+(-g_M)\uparrow\Gamma_+(-g)$。在任一内点的小邻域上取 $M$ 足够大使 $v>-M$，则 $v+(x-y)^2/q>-M$ 对所有横坐标 $y$ 同时成立，截断不影响此邻域。由对偶 $U_{-g_M}\downarrow U_{-g}$。先固定有限读数取极限，再用 $U_{-g}\subset U_h\subset U_g$，得到
$$
 \sup_\Phi |I(\Phi:U_h)-I(\Phi:V)|\le G(P,I,d),\qquad
 c(U_h,\mathcal R(P)'\mid \mathcal R(E))\le 2G(P,I,d).
 \tag{H}
$$
这就给出[平台抬升](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/pulserow/plateau.md)、[两份背景的比较](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/pulserow/matched.md)及[运动词两轨重接](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/armmotion/balance.md)实际所用的有限性和共同薄口消失。此处未得到以任意负半框 $\mathcal R(P^-)$ 作下端的线性估计。

#### 对偶的参数选择

物理真空空间可分。由[能带核性](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/pulserow/physical.md)，任一非空开盒上的 $A\mapsto 1_{[0,n]}(H_{\rm en})A\Omega$ 的像包含在可分子空间内。以整数 $n$ 耗尽能量，再用真空循环性。故单位球的弱算子拓扑紧可度量。递增的弱闭代数在至多可数个参数外右连续。若右极限的单位球多出一个点，从可数基中取一只邻域，与原球不交却与右极限相交。同一个邻域不能服务第二个参数。

若有界开形状 $F_s$ 满足 $s<s'$ 时 $\overline F_s$ 紧含于 $F_{s'}$，则由紧集对偶，在右连续点有 $\mathcal R((\overline F_s)^c)'=\mathcal R(F_s)$。也可以在严格包含前将较小闭形状上移任意充分小的距离。对圆盘和中心化的跑道形，取同位伸缩。只用归一化步长 $h=2^{-j}$，水平段长为整数倍，故跑道形长径比只有可数种。删去可数个半径，全部初盘及[水平词起点](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/pulserow/capped.md)可同时使用对偶。转动、平移及 Lorentz 变换随后由协变性处理。

平台还用到 $P$ 与 $P\setminus\overline E$。在不损失支撑余量的一个参数区间内，令 $J$ 向两侧扩张，$H_*$ 增大，$I$ 向两侧缩小，$d$ 减小，四者均严格。前一形状闭包稍上移便紧含于后一形状。按[平台式 (3)](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/pulserow/plateau.md)中的记号，可保持 $3\rho\beta<H_*<4\rho\beta$ 与 $3\rho\beta/2<d<2\rho\beta$。取两族共同右连续点，所需开口和闭包余量仍成立。直缝和圆缝直接使用[去缝](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/armmotion/seam.md)及[弧线](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/guard/arc.md)的结论。以上没有先调用所有形状的完整对偶。

#### 同一条列上的条带与直臂

沿临界实现列取子列，使 $X(t_i+s)\to X_*(s)$ 局部一致。确实 $X(t)=e^t i(2e^t)$，其中[原格条带率](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/guard/strip.md) $i$ 非负、凸且 $i(w)\le C/w$，故在每个正紧区间有统一的重标度斜率界。固定 $s$，写 $r=e^s$、$z_r=X_*(s)/r$。若 $r_i\to r$，也有 $N_i i(2N_i r_i)\to z_r$。以下取这条列的一份自由超滤及物理网。

先记一种只用正距的比较。设两只有限矩形 $F,G$ 有正距，目标 $F^+,G^+$ 分别严格外包它们且仍有正距。固定超滤极限姿态，在 $F,F^+$ 之间取中间矩形 $U$，第二只用 $V_1$。取网宽远小于两片间距的坐标细网，横截边界且避开顶点，删去 $U$ 中距网小于 $\tau$ 的缝 $W$。按[分片开缝](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/guard/slit.md)取端片 $Y$，固定其直径充分小，使 $F\subset U\setminus Y$。在原格纯态上写 $D=(U\cup V_1)^c$，则
$$
 I(V_1:Y\mid D)=I(U:V_1)-I(U\setminus Y:V_1).
$$
开缝式左侧为 $I(U:V_1)-I(U\setminus W:V_1)$，故**端片的未测费用正好消去**，给出
$$
 I(F:G)\le I(U\setminus W:V_1)+I_Y(B:J)+I_Y(T:DV_1).
$$
末两项是同一开缝中的测后缝头和中段。先固定端片，由[预读细管](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/guard/line.md)可令这两项在格距上极限中任意小。固定缝宽时，各片各有一只严格扩大的轴向包围矩形，互相正离并同 $V_1$ 正离。略增厚两片、略减缝宽，在有限个链式差的共同连续点用[分片传递](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/comparison/tilted.md)式 (2)、(3)，即得原格读数的超滤上极限至多为目标物理读数。内片若有趋零的姿态误差，先用 $U,V_1$ 的余量吸收。反向只需紧内试验的强实现。

在 $a=2r$ 时记 $J_{\mathcal R}(D,D^2,a)$ 为两片深 $D$、长 $D^2$、间距 $a$ 的物理矩形的互信息。对充分大的 $D$，在其内居中放置深 $D-1$、长 $(D-1)^2$、间距 $a+2/D$ 的内片。先固定 $D$，原格条带式与率的斜率界给均角下界 $z_rD^2-O_a(D)+o_i(1)$。逐格选不低于均值减 $1/i$ 的姿态，按上段传到同一物理网，再旋转复位。因此
$$
 J_{\mathcal R}(D,D^2,a)\ge z_r D^2-O_a(D).
$$
[平带下界](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/screening/strip.md)在式 (2)、(4)、(5) 之间只需这个方向。其远端上盖先取有界紧内试验，再用[预读矩形界](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Prior/Result.lean)及穷竭。由此可沿用 $z_r$，无需把所有方向的完整条带极限都与磁率等同。

固定上一节的好半径 $r$。任取 $r_i\to_{\mathcal U}r$，只要 $E_{u/r_i}(t_i+\log r_i)$ 在每个正紧 $u$ 段上沿超滤有界，取其超滤极限 $e_r(u)$，并另置 $e_r(0)=0$。单调性和凹性给出正紧段上的一致收敛。对 $u,w>0$，逐格选两臂条件信息不大于平均加 $1/i$ 的放置。右臂的任一固定有限输出强实现于真实右臂。正项再实现左臂及初盘的紧内试验，负项对初盘用紧外对易和所选半径的对偶。按[直臂式 (8)](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/armmotion/tube.md)，
$$
 d_r(u,w)\le e_r(u)+e_r(w)-e_r(u+w).
$$
这里 $d_r$ 是两臂相对于初盘的物理条件信息。移动半径保留每一紧内支撑。各次放置可依测试而定，始终不更换超滤及物理网。

#### 四步词的递推

对每一好半径，将长度除以 $r$，记
$$
 e(u)=e_r(ru),\quad q(u)=e(u)/u,\quad z=r z_r,\quad A=C(1+M_0)e^{\alpha|s|}.
$$
在[轨道余量](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/screening/rail.md)式 (6) 用 (G)，再按同文式 (5) 的平移求和，横宽 $\rho$ 的费用常数现在可取
$$
 G_r(\rho)=A(\rho^\alpha+\rho^{-\alpha}).
$$
此处是更换长度单位，未假定伸缩不变。两种背景的比较用 (H)，故[有限词](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/armmotion/finite.md)、[同步替换](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/pulserow/replace.md)与[水平拼接](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/armmotion/growth.md)给出非负总量 $C$、拼接差 $d$、轨道修正 $I$ 和 $J=C-I$。

沿用[四步词](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/selection/pulse.md)的两个方向 $X_1,Y_1$，取二进步长 $h$，退让量 $0<\epsilon<1/8$。令 $P_0=X_1Y_1Y_1X_1$、$P_1=Y_1X_1X_1Y_1$、$B_n=X_1^nY_1^{2n}X_1^n$，$D_1$ 为长 $4h$ 的直段。直臂式逐次相加给 $C(D_1^l)\le l e(4h)-e(4lh)$。八段替换给
$$
 C(B_n^m)=C(D_1^{nm})+nm J(P_0)+I(B_n^m).
$$
先令 $m\to\infty$，再令偶数 $n\to\infty$，最后送平带精度到零。周期 $T=4nh$ 中各档横宽 $\rho_j\asymp\sqrt\epsilon\,2^j$，末档 $2^{j_*}=O(T)$ 对已固定的退让深度和 $\epsilon$ 成立。[主体退让](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/armmotion/period.md)的费用中，近端为 $C\sum_j\epsilon G_r(\rho_j)/\rho_j\lesssim A\epsilon^{(1-\alpha)/2}$，含逆周期的项至多为 $C_\epsilon A(1+j_*)2^{\alpha j_*}/T$，两端的固定费用在第一步已除尽。故
$$
 \limsup_n\limsup_m\frac{I(B_n^m)}{4nhm}
 \le -z+C A\epsilon^{(1-\alpha)/2}.
$$
对 $P_0,P_1$ 及任意两份拼接，活动面积 $O(h^3)$，横宽与 $\epsilon h$ 同阶，故 $|I|\lesssim A h^{2-\alpha}\epsilon^{-1-\alpha}$。续臂给
$$
 C(P_0)\le d(P_0,P_1)+d(P_1,P_0)+d(P_1,P_1).
$$
右侧每项减去相应的三份有号 $I$ 后等于 $d(D_1,D_1)\le 2e(4h)-e(8h)$。用总量非负即得
$$
 z\le q(4h)+6[q(4h)-q(8h)]
     +C A(h^{1-\alpha}\epsilon^{-1-\alpha}+\epsilon^{(1-\alpha)/2}).
$$
令 $\epsilon=h^{2(1-\alpha)/(3+\alpha)}$，$D(u)=[z-q(u)]_+$。则
$$
 D(4h)\le \tfrac67 D(8h)+C A h^{(1-\alpha)^2/(3+\alpha)} .
$$
迭代至固定步长，用 $z\le C$ 支付末项。对一般 $u$ 取 $u\le4h<2u$，用 $q$ 不增，遂得
$$
 q(u)\ge z-C A u^{\gamma_0},\qquad
 0<\gamma_0<\min\{\log_2(7/6),(1-\alpha)^2/(3+\alpha)\}.
 \tag{I}
$$

#### 移动半径与时间平均

固定 $v>0$ 充分小。取任意 $\bar Z_p(t_i)\le M_0$ 的列，按上文取紧收敛子列及共同超滤。对每个好 $s$ 及任意 $s_i\to_{\mathcal U}s$，若 $F_v(t_i+s_i)$ 的超滤极限有限，则由凹性
$$
 E_{u/r_i}(t_i+s_i)\le\max(v,u/r_i)F_v(t_i+s_i),\qquad r_i=e^{s_i}.
$$
故 (I) 适用，正紧段的共同斜率界允许把 $r_i v$ 换成 $rv$。若极限无穷，下界自动成立。再用 $X\le C$，两种情形都给
$$
 \lim_{\mathcal U}(F_v-X)(t_i+s_i)
 \ge -C\min\{1,(1+M_0)e^{\alpha|s|}v^{\gamma_0}\}
 \ge -C\sqrt{1+M_0}\,e^{\alpha|s|/2}v^{\gamma_0/2}.
$$
末项乘 $K_\alpha$ 后可积。为在同一超滤下积分，先选一个由好点构成的紧集，使补集的核质量任意小。对每一好点，允许上式右端再扣任意 $\delta>0$，则某个邻域内在超滤中的一组指标上同时成立。否则在半径 $1/j$ 的邻域中逐级挑出反例，按 $j\le i$ 的最大可用级数拼成 $s_i\to_{\mathcal U}s$，矛盾。取有限子覆盖，补集上只用 $F_v-X\ge-C$。先令补集核质量再令 $\delta$ 趋零。对下极限实现列这样做，得到
$$
 \liminf_{\substack{t\to\infty\\\bar Z_p(t)\le M_0}}
 (\bar F_v-\bar X)(t)\ge-C_{M_0}v^\gamma,\qquad \gamma=\gamma_0/2 .
 \tag{C'}
$$
若该部分没有任意迟的时刻则略去它。没有对一个未经证明可测的逐点超滤极限使用积分换序。

回到角带。在 $\bar Z_p>M_0$ 时，由 (A) 保留固定正倍数的 $\bar P_\epsilon$，可支付 $|\bar F_{v_k}-\bar X|$。其余时刻用 (B) 与 (C') 控制负部。取不减门槛 $T_k$，则在 $t\ge T_k$、$\epsilon_{k+1}\le\epsilon\le\epsilon_k$ 上，
$$
 \partial_t\mathcal M-c A_\epsilon
 \ge c'\big(\overline{\mathcal W_\epsilon}
       +p\overline{Z_\epsilon^{\rm ang}}+|\bar F_{v_k}-\bar X|\big)-e_k,\qquad
 e_k=C_3e^{-\min(\gamma/10,0.14)k}.
 \tag{J}
$$
令 $M_k(t)=\mathcal M(t,\log\epsilon_k)$，取 $L>16/c$。在角带中匀速下降并用 $A_\epsilon\ge0$，得到
$$
 M_k'(t)\ge-e_k,\qquad M_{k+1}(t)\le M_k(t)\le M_{k+1}(t+L)+Le_k .
$$
至此，临界列上从共同跑道形到角带输运已有候选推导。这里只需 (C')，保留了 $T_k$ 可以任意迟的量词。

#### 角输运的核编结果

[时间和角度的导数](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Loop/Time/Rate.lean)已在同一物理读数上证明。先错开放置两次求积，再回到同一条对角线，不需要把平面上几乎处处成立的式子直接限制到一条线上。[单肩式](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Loop/Time/Solo.lean)取 $c=1/128$。有了单位臂上界，(A) 末项可以直接取 $-C\epsilon^{1/8}$。[分离省去的权重](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Loop/Time/Retained.lean)时仍须保留 $\bar Z_p$。

[换成有号比较](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Loop/Time/Drift/Transport.lean)时简写 $Z=\bar Z_p$、$P=\bar P_\epsilon$、$F=\bar F_v$、$X=\bar X$。给定 $0\le X\le K$，有 $Z\le 2P$ 和 $F\le (1+u)P+u$，其中 $u=B\epsilon^{3/200}/v\le1$。只在 $Z\le4(1+K)$ 时调用 $X-F\le Dv^\gamma$，即可得
$$
 P-X\ge\tfrac14|F-X|-u(1+K)-2Dv^\gamma.
$$
在另一侧 $P\ge2(1+K)$，直接用 $0\le F\le 2P+1$。这样 (J) 中的绝对值不耗费未控制的短臂上界。

[角带输运](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Loop/Time/Drift.lean)已从 (C') 得到 (J)、`Window.Angle` 和 `Quiet.Budget`。[合并两项输入](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Loop/Time/Ready.lean)时先取共同的 $p$ 上界和 $M$，后二者都与起始开角无关。在同一个 $p$ 上分别使用以下两项。

* [移动半径](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Loop/Time/Lower/Schedule.lean)的 `Lower.Rows`，在同一子列和超滤上给出好半径所需的四步词。由此得 (C')。
* [固定开角](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Loop/Time/Fixed/Table.lean)的 `Fixed.Cost`，只要求在所有充分小的正开角上成立。由此得各张表的迟时有界性。

在这两项下，`Ready.probe` 已为任意非零探针选出一个真实磁聚点和实现它的平静列。`Ready.calm` 对每一条满足窗口条件的列都成立。再用[直臂比较](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Loop/Time/Recovery/Straight.lean)可直接得到短臂读数的消失。固定开角已在下一步解决。仍须构造移动半径输入，并从这样的实现列识别聚点和表值。

#### 固定开角和整面预测

**固定开角的输入已经由临界自由态直接给出。** [Fixed.cost](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Loop/Time/Fixed/Actual.lean)（`1b6d735b9`）适用于 $0<p\le 1/384$、$\exp x\le 1/16$。[固定截角的双侧比较](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Quiet/Price.lean)先估计开缝和圆弧两端的真实条件信息，再由相同的积分预算控制截角和中央读数之差。

[prepare_of_motion、Ready.realize](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Loop/Time/Realization.lean)（`d7950534b`）只在选定平静列这一步留下 [Lower.Late](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Loop/Time/Lower/Late.lean)。它要求在平滑直臂信号有界的迟时，对固定小臂长 $v$，条率与臂斜率的平滑差有 $Dv^\gamma$ 上界，$\gamma>0$。门槛可以依赖 $v$。[同一物理网上的试验](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Loop/Time/Lower/Observation.lean)给出这个估计的充分条件，还需从模型构造这些试验。这个估计现已从[物理网的运动](#共同记录上的磁乘子与标架)推出。因此每只非零磁探针都能取到一条格距列，兼有磁律收敛、平静窗、短臂读数消失和下述整面预测。

**整面预测不依赖角输运。** [Realization.forecast](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Cross.lean)（`42114bede`）取原格律在任一消失格距列上的非零弱极限 $P$。在同一份逐探针依测度收敛的耦合上，记整面真角为 $\Pi$，零时薄带的磁记录之交为 $\mathcal G$。任意二次可积原格读数 $Z_i$ 均满足
$$
 Z_i\longrightarrow X\ \text{于 }L^2
 \quad\Longrightarrow\quad
 E[Z_i\mid\Pi]\longrightarrow E_P[X\mid\mathcal G]\ \text{于 }L^2 .
$$
$X$ 可读整个极限场。先用两侧的柱读数测试反射配对，得到[单侧预测](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Prediction.lean)。两开半空间的记录在补零集后生成全场，因分界面体积为零。用两张有限分箱表逼近 $X$，逐项使用两侧在给定整面后的条件独立性，再用投影收缩去掉分箱。[反射内积](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Form.lean)（`3b8fb7b15`）已在实二阶空间核验。两侧的共同子空间正是整面记录空间，正时间投影映满该空间。局部面片与物理空间的联系见下节。

#### 磁场在同一物理网的实现

设原格立方格距 $a_i=\exp(-t_i)$ 趋零，自由临界态沿该列磁场弱收敛到非零律 $P$。在同一耦合上读各格自旋和极限场。[投影输运](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Transport.lean)（`7ccc734cee`）把条件期望的二阶收敛与耦合空间上的随动正交投影收敛相互转换。从条件期望推出投影收敛时，只须在稠密的有界连续磁柱上验证，故不需要原格读数有连续版本。

[时间零面的等距嵌入](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Embedding/Physical.lean)（`846ae4868`）先投到整面真角，再把无限格整面送入有限自由盒和有限数字的共同细化。格距取任意自由超滤 $U$，盒及数字精度按同一个 $V\le\mathrm{mesh}(U)$ 取极限。真空逐次对应常数一和真实的平方根振幅。给定 $s>0$，每步用两格的正转移，取 $\lfloor e^{t_i}s/2\rfloor$ 步。[平移极限](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Embedding/Forward.lean)（`aa85d883b3`）和[热演化](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Embedding/Regular.lean)（`5d6a3037d5`）给出
$$
     e^{-sH}j h = j E_P[h\circ\tau_{s e_0}\mid\mathcal G].
$$
令 $s\downarrow0$，由磁平移强连续性，$jL^2(\mathcal G)$ 在有限物理能量的闭包内。对有界实 $h$，[原格代表](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Embedding/Reading.lean)保留同一界，其[逐点平方](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Embedding/Power.lean)也代表 $jh^2$。

为验证 $j$ 的值域在局部观测从真空生成的闭空间 $\mathcal K_0$ 中，先作局域截断。对有界紧支磁柱，用[带条件的远端估计](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Remote.lean)在[固定物理大小的窗口](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Embedding/Local/Tail.lean)逼近整面预测，窗口可以依赖误差。仅在这个窗口内提高真角的数字精度。[有限数字乘法](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Hole/Reading/Action.lean)作用在真空后给出局域向量。再用实磁柱的稠密性并分实虚部，得到[整个磁空间的包含](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Embedding/Sector.lean)（`a35fdcfa04`）。[同一个映射](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Embedding.lean)（`19a82c175b`）保持真空及热演化的全部矩阵元。这里没有证明 $j$ 满射。


#### 闭矩形、分离并和区域信息

[闭矩形的磁芽](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Contact/Rectangle.lean)（`847fef2273`）与[有限分离并](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Local/Union/Weak.lean)（`8588f00c6a`）已得到弱极限的上包含。格点允许离开面片 $o(1)$，读数只需有一致的二阶界。将测试向量投到固定的稍大开盒，由原格盒的强投影收敛得出极限在该磁记录中可读，再取递减邻域之交。

有限分离并还有一步交并换序。[正距联合律](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Contact/Dominated.lean)（`edb02bc7e`）对独立边缘积绝对连续。证明在独立样本律与对角样本律之和下同时恢复两侧的磁事件，把原格密度的 $3/2$ 阶矩传为统一截断界。对[逐级缩小的两族事件](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Contact/Pair.lean)取乘积代表的下极限，在边缘积上交换递减交和乘积，再把零测集送回原律。这里仅需单向绝对连续。[有限归纳和小片极限](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Contact/Piece.lean)（`8dd86e4e3`）由此得到面片信息域 $\mathcal J$ 的上包含准则。

原格恢复的另一个方向用到内外两项物理输入。在区域内部，每一只闭小方窗的有界磁芽都要能从稍大的面窗用真角强逼近。在外侧，略放大后的面窗读数与磁场配对的每个弱极限，都要能在一个固定的内开集上用任意小而彼此分离的片逼近。给定这两项，[六个区域的投影输运](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Contact/Collar/Lattice/Transport.lean)（`fc96c77bf`）对共同连续点成立，允许移动网格和边界取整。六族各只排除至多可数个参数值。[外侧缓冲结论](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Footprint/Exterior.lean)（`2385519697`）已对实际六族成立，证明使用原格的细缝和交点估计。

内侧分两步。[四片的联合重抽](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Hole/Four.lean)（`c346249bd5`）由一个局域自伴算子对真空、一次磁读数的作用，以及分离处的对易和三步同层乘法，推出在内盒、远端及两条细缝上的强逼近。下文已证前两项，三步同层乘法仍待接通。[删除两条细缝](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Seam.lean)（`44154038e4`）已直接在原格真角上证明，对有界三维试验一致，已知记录允许包含整个远端。

移动半径一侧，[直径处的移除](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Loop/Time/Lower/Plane.lean)（`aa2798283c`）已从时间零面的局域化、兼容性和放大等性质导出。[进入移动半径估计](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Loop/Time/Lower/Measured.lean)仍需从实际物理网上给出这些性质及圆周覆盖等输入。

#### 四片重抽与薄带的交换

[薄带算子](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Sheet/Insertion.lean)（`b0972bd760`）先在原格作乘法、沿时间平移到另一个偶高度，再投回整面。两个朝向在整个磁子空间上都实现同一乘法，取平均得到自伴收缩 $L$。对有界实磁芽 $h$，[两次作用](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Sheet/Column.lean)（`222c02b5a7`）分别给出 $L\Omega=jh$ 和 $Ljh=j(h^2)$，其中 $|h|\le1$。

设 $A$ 是原格时间一步转移，$U_i$ 是沿第 $i$ 个空间坐标的一格平移。[整面估计](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Cone/Bound.lean)（`7a1af9e4f4`）给出
$$
   \|(1-U_i^2) A^{16m}\|\le 8192/(m+1),\qquad m\ge1 .
$$
证明沿两个对角方向应用反射正性，再作[混合差分的二倍递推](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Cone/Mixed.lean)。正规算子的高次幂消去了依赖测试向量的常数。[带正热隙的两端](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Cone/Ray/Physical.lean)（`8b796e4346`）可分别沿同一空间方向远移。若任意充分大的两次独立位移给出的矩阵元均为零，则原位置的矩阵元也为零。

在嵌套细化上，先固定外行，再取盒及数字精度的共同极限。给四个带缓冲矩形分别选择一个分离方向。[远端比较](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Sheet/Mirror/Piece.lean)（`0aa804ad73`）在该侧的任意有限制备词上比较薄带与重抽的两种次序，先固定中间的正热隙，取整面极限后再令热隙趋零。[投影极限](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Sheet/Exchange/Limit.lean)和[制备词的稠密性](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Sheet/Exchange/Remote.lean)把这个比较转成物理空间的算子等式。[四片逐一交换](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Sheet/Exchange/Piece.lean)（`1680000db6`）成立。要推出[内侧恢复](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Sheet/Interior.lean)，还需要三次指定的同层乘法。后续的[区域放大](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Contact/Outer/Pose/Recovery.lean)还用到分离乘积和空间刚性。

在聚点选择中，[多环有限秩逼近](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Relative/Return/Rank/Fit.lean)已在原格临界自由态上给出。[有限秩返回估计](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Relative/Return.lean)（`5b4a096c58`）适用任意趋零格距列和符合生成条件的切口，其代价常数随层号至多六次增长。

#### 临界环面的配分函数

令 $Z_L$ 是边长 $L$ 的三维周期盒在 $\beta_\chi$ 的配分函数。对全部偶数 $L\ge32$，[倍增差估计](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Pressure.lean)（`0ab4915f51`）给出同一个常数 $C$，使得
$$
   |\log Z_{2L}-8\log Z_L|\le C .
$$
[局部比较](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Pressure/Block.lean)把每一块新增铁磁边带来的对数增量夹在自由小盒的增量与该增量加一个常数之间。下界用铁磁单调性，上界用边界角分布的交叉估计。边长加倍后，每一块有[八个互不相交的提升](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Pressure/Grid/Jump.lean)，其自由小盒增量相同。取 $r=\lfloor L/32\rfloor$，至多用 $64^3$ 块即可覆盖全盒。另一侧不等式来自压强的单调性。沿倍增尺度求和得到斜向转移所需的[体积项余量](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Pressure/Asymptotic.lean)，即 $\log Z_L-L^3 p_\infty=o(L)$。

#### 物理平面的平移和真空分离

[空间平移](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Cone/Physical.lean)（`ebc93cf530`）已在同一个嵌套细化的物理 Hilbert 空间上实现。两个空间方向的平移与时间演化合成强连续平移群，保持真空，协变地搬移局部代数。时间平移不变向量也在所有空间平移下不变。

设两矩形之间沿第一空间坐标有间隔 $d>0$。[水平分离的短时间对易](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Loop/Time/Lower/Axial/Result.lean)（`229666ebff`）对 $|u|<\min(d/40000000,1/2)$ 成立。若有界区域中的算子 $X$ 满足 $X\Omega=0$，则它消去移至足够远处的每个有限制备词。证明在每次插入时用[时间解析延拓](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Protect/Time.lean)，再以正热隙下的[空间差分估计](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Cone/Physical/Reach.lean)将零矩阵元传回原处。因此 [真空分离有界区域的代数](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Protect/Bounded.lean)（`b2d4edb6c3`），并对其对易代数循环。

[单位速度的局部对易](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Loop/Time/Lower/Corner/Result.lean)（`eba699cf22`）已推广到所有欧氏方向。只要 $|s-r|<|x-y|$，两点就各有一个开邻域，在时刻 $s,r$ 的相应代数逐元对易。

[空带上的指数衰减](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Loop/Time/Light/Slab/Band/Decay.lean)（`638fd6d2c8`）已在两个坐标方向核过。它给出[四片重抽所需的三次乘法](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Sheet/Exchange/Band.lean)，进而得到[物理小窗生成及分离乘积](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Physical/Generation.lean)（`715586de9e`）。这里取同一非零磁聚点上的格距列和细化。

[矩形的短时间滤波估计](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Loop/Time/Lower/Duality/Result.lean)（`8c7096d9f6`）已从自由临界态证明。代入后（`fb2f0e1fe5`），每个非零磁聚点都给出[任一非空开窗的真空循环性、外部局域性和时空真空](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Physical/Ground.lean)（`1aa3cd316d`），以及[嵌套窗的张量分解、物理空间的可分性和全局不可约性](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Physical/Split.lean)（`c49edbbcba`）。可分性用[真空在第一因子上的循环性](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Physical/Separable.lean)得到。取趋向真空的一列有限张量，在第二因子上只会用到可数多个向量，它们的闭线性包就是整个第二因子。再给出同一网上的平面刚性和时空运动，即可构造[移动臂试验的物理输入](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Physical/Source.lean)（`4c4757d6d9`）。

#### 四孔的共同权

在有限角格上，把四柱和补集分别沿时间分半，记归一化的两份正矩阵为 $P,Q$。两个时间空段均长 $g$，其余两段均长 $L$，周期 $t=2L+2g$。[三份迹](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Pressure/Thermal/Joint/Four/Trace.lean)分别给出内双面、外双面和未切环面的配分。由[两份振幅的重叠](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Pressure/Thermal/Joint/Four/Overlap.lean)得到保真度下界。两份双面的总面积恰为原面积的两倍，所以配分比中体积项相消。[消去体积项后的估计](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Pressure/Thermal/Joint/Four.lean)（`e44841a682`）为
$$
     F(P,Q) \ge \exp(-Kt-\varepsilon R).
$$
其中 $K$ 与比例无关。给定 $C,\varepsilon>0$，取充分大的尺度 $R$，各段空间宽度与周期 $t$ 在 $[R,CR]$ 内，再取足够细的角格。结论同时适用于所有满足上述关系的 $L,g$。

[共同权比较](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Balance/Common.lean)（`4f8b64f7b5`）适用于任意有限维的迹一正矩阵。设 $F(P,Q)\ge e^{-Mr}$，取 $M>0$ 和 $C\ge 8M$。先给定损失 $\eta>0$，即可选出一个正指数 $s$。对所有充分大的 $r$，若两矩阵按四种镜像方向都满足[热模估计](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Balance/Turn.lean) $\mathrm{Faces}(C,r,s,\eta/680)$，则有一个正定权 $e^{-Mr}1\le h\le e^{Mr}1$。在十六份上放同一个 $h$，记所得张量积为 $H$。对每个正定联合权 $J$ 都有
$$
  \sqrt{\operatorname{Tr}(PH)\operatorname{Tr}(QH^{-1})}
  \le e^{\eta r}\sqrt{\operatorname{Tr}(PJ)\operatorname{Tr}(QJ^{-1})}.
$$
这里的维数可以在选定 $s$ 和尺度阈值以后再定。

[时间两端的分离](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Balance/Joint/Ends/Compare.lean)（`c87db6fea0`）和[空段的剩余热幂](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Balance/Joint/Slab/Weight.lean)（`8b6125d422`）把联合权的代价归到一个开口矩阵的[三因子展开](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Balance/Joint/Ends/Projective/Bound.lean)。

在真实角格上，[三角柱的矩形分解](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Pressure/Thermal/Triangle.lean)控制所需的系数和，再把镜像比较传到四只等大的孔。记短内柱的权为 $h$，配分为 $Z$，记向外延长后用 $h^{-1}$ 的四孔配分为 $Z_4$，临界压强为 $p$。[共同权估计](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Pressure/Thermal/Joint/Row.lean)（`9c01360033`）给出
$$
 Z^4 Z_4 \exp\big(8d(u-b)tp\big)
 \le \exp\big(2(2d+2a)(2u+2v)tp + K(q)(b+g)+\varepsilon R\big).
$$
其中 $K$ 只依赖整数 $q$。对[尺度、整除和余量条件](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Pressure/Thermal/Joint/Row/Estimate.lean)内的几何，取充分细的角格后，可选同一个正定权适用于所有辅助外宽。

[外部棋盘估计](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Defect/Mark.lean)（`3fed7c3d63`）已经接到[实际开口](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Loop/Time/Lower/Quiet/Defect/Mark.lean)（`123e6af451`）。[内柱的消去估计](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Loop/Time/Light/Slab/Inner/Result.lean)（`e6b64ccebc`）允许两端取任意满足条件的 Gram 因子。[带插入的拼接](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Loop/Time/Lower/Duality/Cost.lean)（`2c7262c823`）在同一份几何、格点和时间步数上合并这些估计，已允许任意外部矩阵。

#### 共同记录上的磁乘子与标架

以下取任一非零磁聚点和实现它的一条格距列，在同一份物理平面网上进行，除临界自由态、原格场和非零探针外没有前提。

* **磁乘子的极大交换性。** 有界局部磁读数在物理空间上生成的代数等于自身的对易代数，真空在它之下的轨道闭包恰为磁空间，见 [`Magnetic.magnetic`](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Arm/Magnetic.lean)（`6c384e83cd`）。取两只互离的开窗，先由[环带上的有限标签](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Arm/Collar/Mixing.lean)和[后验预测](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Arm/Collar/Forecast.lean)把真空写成两侧磁读数的极限，再把[外部的对角读数压缩为磁乘子](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Arm/Full/Compress.lean)。这里用交换代数的谱表示直接证明极大性，未用原稿中三份读数的逐块比较。
* **两孔的条件乘积。** [联合律](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Arm/Collar/Joint.lean)（`152f12aa28`）给出公共记录和两侧记录的条件乘积坐标，[两份重抽](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Recovery/Plane/Arm/Product/Physical.lean)（`8e135aedce`）在其上严格为正并满足六个乘子的交换式。孔可取有限个方窗的并。
* **分离标架。** 把两孔定理用于多孔之并，得到四孔与五孔坐标及其细分，再由轴向分离给出支撑的二分。于是磁空间以外的每个向量都能被某个磁乘子移动一段确定的距离，而该乘子在任意大的方窗内局部作用，见 [`Frame.separated`](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Loop/Time/Lower/Frame/Physical.lean)（`98ee243392`）。
* **运动、平静窗与共形片。** 由前两项，[每个临界聚点的物理网](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Rigid/Special/Axis/MagneticNet/Result.lean)（`319f9f2b8b`）都有平移、推进和零剪切，移动臂估计 `critical_late` 与平静窗的角表 `critical_ready` 随之成立。平静列上的两种取等给出一份伸缩协变且带局部反演的聚点，即 `critical_patch`。

* **物理网的伸缩。** 在同一平静列的物理网上，未来锥的模群实现整张网的平面伸缩，保持真空，见 [`physical_dilates`](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Rigid/Special/Axis/Dilation/Physical.lean)（`33204cda01`）。由轴上双锥的模对数读数得到两只反向锥的生成元互为相反数，再从有界圆盘逐步覆盖全部开区。这里没有假设磁场共形。

这里只得到**某一份**聚点共形。每份聚点都共形还需要应力迹的谱、平静窗的绝对高度、峰宽和两份迹的交换，见[逐聚点共形与热环](#逐聚点共形与热环)。

#### 平静窗中的两种极限

设 $L_k=(2L+10)(k+1)$。称 $s_i\to\infty$ 与严格递增的 $k_i$ 构成平静列，若 $s_i\ge T_{k_i}+2L_{k_i}$，且写 $m_i=M_{k_i}(s_i)$ 时
$$
 \sup_{|u|\le L_{k_i}}|M_{k_i}(s_i+u)-m_i|\longrightarrow0 .
$$
同列的方差单位磁场设已收敛到 $P$。$I$ 为固定紧区间。以下所有积分的时间变量平移 $s_i$。沿 (J) 的相邻角不等式迭代，固定 $k$ 后有
$$
 \limsup_i\sup_{u\in I}|M_k(s_i+u)-m_i|\le C e_k .
$$
下界在同一时刻直接用角序。上界只需向前走 $L(k_i-k)$，最终仍在平静窗内，损失至多 $L\sum_{j\ge k}e_j$。故对 (J) 在稍大区间积分，
$$
 \limsup_i\int_I\bigl(A_{\epsilon_k}+\overline{\mathcal W_{\epsilon_k}}
       +\overline{Z_{\epsilon_k}^{\rm ang}}+|\bar F_{v_k}-\bar X|\bigr)
                             (s_i+u)\,du\lesssim_I e_k .
 \tag{7}
$$
在对角 $k=k_i$，同一积分趋零，此时不指定速度。由 (A) 还得 $\limsup_i\int_I\bar P_{\epsilon_{k_i}}(s_i+u)\,du\lesssim1+|I|$。小误差项用 $\bar Z_p\le2\bar P_{\epsilon_{k_i}}$ 吸收。取任意固定的单位区间，右边常数与它的位置无关。按核移时比较，对每个固定 $u\in\mathbb R$，
$$
 \limsup_i(\bar Z_p+B)(s_i+u)\le C .
$$

这里对 $u$ 先固定再取上极限。因而 (D) 逐有限档使用时，每个辅助尺度可直接用同一常数。每档求和后再送末框至无穷，(G) 对固定形状的所有放大比例可取共同常数。这允许在平静列上把上段的轨道费用 $G_r(\rho)$ 取成常数。也可直接用 (R10) 在所需固定比例的小高度上取有限上盖。

若 $\psi\in C_c^2(\mathbb R)$，则
$$
 \int \psi f=\int(\psi-\alpha^{-2}\psi'')\bar f .
$$
把指数核在零点左右分开，导数的跳跃为 $-\alpha^2$，分部积分即得。这里的各项按所给指数核绝对可积，所以紧支试验可与核交换。令 $f_k=F_{v_k}-X$。由 (7)，平移后的 $f_k$ 对 $\psi$ 的积分，其绝对值的上极限至多为 $C_I e_k\|\psi\|_{C^2}$。再用 $f_k\ge-C$，对 $f_k+C$ 以两层宽 $\tau$ 的光滑示性函数作夹逼。短于 $2\tau$ 的区间下界直接用 $-C$。取 $\tau=e_k^{1/3}$ 得
$$
 \limsup_i\sup_{[a,b]\subset I}
    \left|\int_a^b f_k(s_i+u)\,du\right|
 \le C_I(\tau+e_k\tau^{-2})\le C'_I e_k^{1/3}.
 \tag{8}
$$
对角仍只取趋零。对 $H_{\epsilon_k}-m_i$ 作核反演，同一份常数 $m_i$ 不变，因 $\int\psi''=0$。

取 $X(s_i+\cdot)\to X_*$ 局部一致。先固定这条列的一份超滤与物理网。对**每个** $r>0$ 可各自选 $r_i\to r$，使
$$
 \limsup_i F_{v_{k_i}}(s_i+\log r_i)\le X_*(\log r).
$$
对任意固定邻域在其中取非负光滑概率密度，对角的弱收敛给平均值上界。让邻域半径充分慢地趋零即可。对任意固定 $u>0$，最终 $r_i v_{k_i}\le u$，故
$$
 E_{u/r_i}(s_i+\log r_i)\le
  (u/r_i)F_{v_{k_i}}(s_i+\log r_i).
$$
由此取上文的 $e_r$，有 $0\le e_r(u)\le uz_r$，$z_r=X_*(\log r)/r$。正紧段上一致收敛，近零用单调性补齐。对每个好半径，式 (I) 反向给 $e_r'(0+)\ge z_r$，故初斜率取等。不对不可数多个半径同时抽普通子列，也不要求 $r\mapsto e_r$ 可测。所有半径先在一份网上可用，再移去每种额外形状的可数个坏半径。

#### 同一物理网上的两种取等

固定好半径，沿用除以 $r$ 后的归一化。记 $s_D=\sup_{n\ge1} C(D^n)/(nh)$，$D$ 取 $X_1,Y_1$ 两种同向步。四步词中，当 $B_n=P Q$、$P=X_1^n$、$Q=Y_1^{2n}X_1^n$ 时，
$$
 C(B_n^m)\ge m\max\{2C(X_1^n)+C(Y_1^{2n}),d(P,Q)\}.
$$

在 (I) 之前的两项上界中保留这份下界，先送 $m$ 再送偶数 $n$。由超可加性，
$$
 \max\left\{\frac{s_{X_1}+s_{Y_1}}2,\
   \limsup_{2\mid n,\ n\to\infty}\frac{d(P,Q)}{4nh}\right\}
 \le q(4h)-z+6[q(4h)-q(8h)]+C(h/\epsilon+\sqrt\epsilon).
$$
两种用法的参数次序不同。

* 固定 $\epsilon$，令 $h\downarrow0$。同向拼接差 $C(D^{n+1})-C(D^n)$ 不减，所以上确界等于 $h s_D$，$d(D^m,D^m)\le mh s_D$。固定物理时长 $T$，取 $m=\lceil T/(rh)\rceil$。步进斜率与累积高度在固定紧区间上一致逼近严格速度 $\mu=(1-\epsilon)/r$ 的直线和抛物线。因而恒速臂的每份紧内试验最终都落在对应步进臂内，初盘不变。由[运动管的有限试验](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/armmotion/tube.md)得
    $$
       \delta_{\mathcal D_r}(X_\mu^-:X_\mu^+)
                 \le C(T/r)\sqrt\epsilon .
    $$
    这里 $\delta$ 表示两端相对初盘的条件信息。送 $\epsilon\downarrow0$，按[四角的内部耗尽](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/armmotion/end.md)取得同一物理网上的圆盘四角模群等式。
* 取 $\epsilon=h^{2/3}$，沿二进 $h\downarrow0$。上式右端趋零，因为 $q(0+)=z$。在[标记试验](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/surplus/trial.md)中，固定平台半宽 $B_*$。从中间三分之一的标记里每隔 $2B_*$ 以上选一份，至少有 $cnh/(B_*+h)$ 份。它们在同一后继臂上的单侧费用之和，由同向增量单调性及链式控制在共同退让费用加 $d(P,Q)$ 以内。退让的低层费用除以 $nh$ 后为 $O(\sqrt\epsilon)$，高层先送总长度、再送层数后消失。因此最小费用的上极限至多是上式右边的 $C(B_*+h)$ 倍。每个 $h$ 之后才选足够大的偶数 $n$，使 $nh\to\infty$ 且当选费用趋零。这给[射线判别](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/surplus/ray.md)所需的同一份试验和完整后继臂。

对每一族递增角区，另删可数个右跳仍有任意小的好半径。以 $a=2r$，$H_d=v-x^2/(d-q)$，后一结论先给
$$
 \mathcal F(\{0<a-q<a,\ 0<H_a<a\})
     =\mathcal F(\{0<a-q<a,\ H_a>0\}).
$$
给定 $A,B>0$，选 $a\le\min(A,B)$，作推进 $q\mapsto Aq/a,\ v\mapsto av/A$。截断高度变成 $a^2/A\le B$，无上端的锥仍无上端，按包含夹住。平移 $q$ 即给任意 $d$。两份等式始终使用同一真空、局部网和运动群。

#### 相邻开角与双半径

以下写 $\int_I$ 时将时间平移 $s_i$，先固定 $k$ 再对 $i$ 取上极限。令 $\epsilon=\epsilon_k$，$f_k=F_{v_k}-X$。对固定 $0<c_0<C_0<\infty$，在 $c_0\epsilon\le b\le C_0\epsilon$ 上，
$$
 \limsup_i\int_I\mathcal U_{2b}\lesssim_I e_k,\qquad
 \limsup_i\int_I(G_b-f_k)_-\lesssim_I e_k .
$$
第一式由单肩估计。远段权 $b\mathbf1_{\theta\ge b/C}/\theta$ 和近段权 $\theta^{1/12}\mathbf1_{\theta\le Cb}$ 分别由 $C'c_\epsilon$ 和 $C'\epsilon^{1/12} c_\epsilon$ 控制。窗口中非负原量的积分由其平滑值在稍大窗中的积分控制。第二式用[角变分式 (3)](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/modular/angle.md)，先扣去 $bX+4\mathcal U_{2b}$。余下保留的角区 $\theta\ge b/2$ 可读 $F_{v_k}$，硬截角的损失仍按 (B) 以前的三段估计支付，因为 $\mathbf1_{\theta<b/2}\le b/(2\theta)$。其平滑值在窗内为 $O_I(\epsilon_k^{3/200}/v_k)$，已含在 $O_I(e_k)$ 内。

令 $G=\langle G_b\rangle_\epsilon$。按[同号割线的角序](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/secant/slide.md)，$G_b$ 随角递减，故 $G\ge G_\epsilon$。于是 $(G-f_k)_-$ 的平滑值在稍大固定窗内的积分也由上述两项控制。另一方面，
$$
 \int_I(\bar G-\bar f_k)
    =\pi^{-1}[M_k]_{\partial I}
       -2\int_I\overline{\mathcal W_\epsilon}
       -\int_I\bar f_k .
$$
右端是 $O_I(e_k)$，故对正部先在稍大窗付费，再去掉平滑，得到 $\int_I|G-f_k|\lesssim_I e_k$。保留角区间 $[0,u\epsilon]$ 的幂平均质量 $u^p$，可同时对任意 $0<u\le1$ 使用
$$
 u^p\int_I(G_{u\epsilon}-G_\epsilon)
  \le\int_I(G-G_\epsilon)\lesssim_I e_k .
 \tag{9}
$$
第一个不等式逐个 $i$ 成立，右边与 $u$ 无关，故可先作无穷加权求和再取上极限。特别地，在任意固定正紧倍数范围有 $\int_I|G_b-f_k|\lesssim_I e_k$。角度大于 $\epsilon$ 时上侧仍用 $G_b\le G_\epsilon$。由 (8)，$G_b$ 在任一子区间的有号积分是 $O_I(e_k^{1/3})$。

令 $U_b$ 为实角势，即 $M_b=b^{-1}\int_0^b U_a\,da$。由 $U$ 不减，对固定 $0<c<C<1$，在对角上有
$$
 \sup_{c\epsilon\le b\le C\epsilon}
 (|U_b-H_\epsilon|+|M_b-H_\epsilon|)
 \le C_{c,C,p}(M_\epsilon-H_\epsilon).
$$
把单调函数写成常数和非负阶跃的积分。对跳点 $w\epsilon$，均匀角和幂平均对跳点左方的质量分别为 $w$ 与 $(w^p-pw)/(1-p)$，$M_{z\epsilon}$ 给 $\min(w/z,1)$。在 $z\in[c,C]$ 上直接以这两个质量的差比较即可。因此 (7) 与核反演在对角给 $U_b-m_i$ 和 $M_b-m_i$ 的紧支光滑试验界 $O_I(e_k)$。

再令两个对数半径都在 $s_i+I$ 内，将 $b$ 在 $[c\epsilon,C\epsilon]$ 按 $db/\epsilon$ 平均。把 $M_b$ 扣去两个 $G_b$ 原函数各乘 $\pi/2$，所得函数在两变量上均不减，偏导为各自的 $\pi W_b^-$，上标表示异号作功。正方形两对角顶点的值差等于 $2\pi\int_I W_b^-(e^{s_i+t},e^{s_i+t})\,dt$。该量按角平均由 (7) 控制在 $O_I(e_k)$ 内。把两份原函数加回，分别只用 $G_b$ 的有号积分，得到 $M_b$ 在整个正方形上的振幅按角平均为 $O_I(e_k^{1/3})$。与对角的一份光滑概率试验合并，就得到 $\sup |M_b-m_i|$ 的同样平均界。再由角序及 $M_b\le U_b\le2M_{2b}-M_b$，两侧各留一段固定角比即可控制内层实角。若需较大倍数，先回退固定档数，$e_k$ 只差固定倍数。

### 从两种取等到单个共形场

**数学候选，待复核。** 设 $P$ 是上一段平静列的方差单位磁场极限。目标是证明 $P$ 的全部磁矩共形，且对每个实数 $s$ 都有 $S_sP=P$。这里 $S_s$ 先将位置换成 $e^s x$，再按原约定重作归一。在 $P$ 的伸缩轨道闭包中选出一个共形场 $Q$，用它判定 $P$ 自身的应力迹。

#### 同网输入及伸缩闭包

沿用上一段固定的实现列、自由超滤、物理真空 $\Omega$ 及局部网 $\mathcal F$。在物理真空生成空间 $\mathcal K$ 中记磁子空间为 $\mathcal H$。由[同盒四阶亏损](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/aperture/drift.md)所得的普通增长、二荷估计及柱曲率给出[共同压强界](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/cofinal/bound.md)。对每个 $\alpha>0$，$\sum_{i\ge2}2^{-\alpha|i-j|}\Pi_{2^i}\le C_\alpha$ 直接由 $\sup_n\Pi_n<\infty$ 及两条几何级数得到。[内矩阵因子](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/screening/matrix.md)、[紧内物理实现](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/pulserow/physical.md)和[开盒循环](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/cofinal/open.md)给出真空生成空间上的局部网。其可分性由单只开盒的真空循环及逐整数能带的核分解得到。用[物理楔推进](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/armmotion/boost.md)的平移正谱、Poincaré 协变及真楔的几何模作用。记 $H$ 为时间生成元，$U(t,0)=e^{itH}$。

上一段在这同一份网上给出[去掉射线高度的等式 (2)](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/surplus/ray.md)和[圆盘四角的模群等式 (8)](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/armmotion/end.md)。前者用于把有界剖面的高度限制撤去，后者给分处左右角的两个改动取等。两者均在同一个真空上使用。先为每个固定半径选择相应的移动半径，再由可分性删去各递增族至多可数个右跳。对固定的四份连续角表，取共同的好直径从下趋向目标值，紧内片有严格余量，递增代数的真空图给模酉强收敛。再用紧内截断的角改动穷竭全部开角区，因而四角式可用于任意正直径。各族所用的好半径允许不同。

每个 $Q\in\overline{\{S_uP:u\in\mathbb R\}}$ 也由一条平静列实现。取 $S_{u_j}P\to Q$，将第 $i$ 个中心的场律记为 $\mathcal Y_{s_i}$。按[有界时移的收敛](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/normalization.md)，固定 $j$ 后选严格递增的 $i=i(j)$，使 $\mathcal Y_{s_i+u_j}$ 与 $S_{u_j}P$ 距离小于 $1/j$，$|u_j|\le L_{k_i}/4$，且 $h_j=\lfloor k_i/2\rfloor$ 严格递增。由 (J) 后的相邻角不等式，在 $|v|\le L_{h_j}$，写 $t=s_i+u_j+v$，有
$$
 M_{k_i}(t)\le M_{h_j}(t)
 \le M_{k_i}\bigl(t+(k_i-h_j)L\bigr)
             +L\sum_{\nu=h_j}^{k_i-1} e_\nu .
 \tag{Ax1}
$$
确实 $L_{h_j}+(k_i-h_j)L+L_{k_i}/4\le L_{k_i}$ 对充分大 $i$ 成立，故两端都在原窗内。$T_k$ 不减，新中心仍满足 $s_i+u_j\ge T_{h_j}+2L_{h_j}$。指数尾和及原窗振幅均趋零，于是新窗振幅趋零。下文对 $P,Q$ 分别使用各自平静列上的两种取等。伸缩连续性来自固定 Schwartz 测试上的场律收敛、测试的尺度变换连续性和归一分母严格正。由 (Ax1) 重选的列只在每个固定 $u_j$ 上用一次这条连续性。

#### 抛物截锥的模对数矩

对含开盒且有开类空补的区域 $D$，置 $K_D=-(2\pi)^{-1}\log\Delta_{\mathcal F(D),\Omega}$。以 $|B|[\eta]$ 表自伴生成元 $B$ 的谱绝对一阶矩。这里补出[截锥一阶矩](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/armmotion/moment.md)所需的半侧包含和形式域计算。

取 $q=z-t,v=z+t$，横坐标为 $x$。令
$$
 W_0=\{q>0,\ v>0\},\qquad
 W_\lambda=\{0<q<1/\lambda,\ v>x^2/(1/\lambda-q)\},\qquad
 K_\lambda=K_{W_\lambda}\quad(\lambda>0),
$$
并记 $K_0=K_{W_0}$。各代数有循环分离真空。$e^{itK_0}$ 将 $(q,v)$ 送为 $(e^{-t}q,e^tv)$，因而把 $W_\lambda$ 送入 $W_{e^t\lambda}$，当 $t\ge0$ 时后者含于 $W_\lambda$。对 $W_1\subset W_0$ 用[半侧模包含公式 (4)](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/energy/horizon.md)的负模时间版本，再按楔推进共轭，得到同一个 $Q_0\ge0$ 满足
$$
 e^{itK_\lambda}=e^{i\lambda(1-e^t)Q_0}e^{itK_0},\qquad
 e^{itK_0}Q_0e^{-itK_0}=e^tQ_0 .
 \tag{Ax2}
$$
这里用该页所引的 Araki 与 Zsidó 的半侧模包含定理 2.1。它还给 $\mathcal F(W_1)=\operatorname{Ad}e^{iQ_0}\mathcal F(W_0)$，$e^{isQ_0}$ 在 $s\ge0$ 时将楔代数送入自身。由 Borchers 关系，$W_0$ 的模共轭 $J$ 满足 $JQ_0J=Q_0$。

若 $U_v(h)$ 增加 $v$，则楔 $W_-=\{q>0,v>-1\}$ 的模酉为 $U_v(e^t-1)e^{itK_0}$，把 $v$ 送为 $e^tv+e^t-1$。当 $t\ge0$ 时也把 $W_1$ 送入自身。对 $W_1\subset W_-$ 再用同一定理，比较 (Ax2) 在 $\lambda=1$ 的值，得到 $e^{isQ_0}=e^{isQ_-}U_v(-s)$，其中 $s=1-e^t$，$Q_-\ge0$。对 $s_1+s_2$ 既用此式又用两个小参数的乘积，消去左端 $e^{is_1Q_-}$ 和右端 $U_v(-s_2)$，可知 $U_v(-s_1)$ 与 $e^{is_2Q_-}$ 对易。由群律 $Q_0$ 与 $U_v$ 强对易。

谱定理给 $\int_{\mathbb R}\|(e^{itB}-1)\eta\|^2\,dt/t^2=2\pi |B|[\eta]$。在 $|K_0|[\eta]<\infty$ 时，用 (Ax2) 的乘积及反向分解，零点附近 $\lambda(1-e^t)$ 与 $t$ 的换元有有界双向导数，远端的积分由范数控制。于是 $|K_\lambda|[\eta]<\infty$ 当且仅当 $Q_0[\eta]<\infty$。有限时两项酉增量的范数均为 $o(\sqrt{|t|})$，这是用 $|e^{ix}-1|^2\le C|x|$ 作支配收敛。矩阵元差商中的交叉项遂趋零，给出
$$
 K_\lambda[\eta]=K_0[\eta]-\lambda Q_0[\eta].
 \tag{Ax3}
$$

记增加 $q$ 的平移为 $T(u)=e^{-iuP_0}$，$P_0\ge0$。设 $|K_0|[\eta]+P_0[\eta]+Q_0[\eta]<\infty$。对 $u>0$ 取 $\lambda'=\lambda/(1+u\lambda)$。由开集公式，
$$
 \operatorname{Ad}T(u)\mathcal F(W_\lambda)
       \subset\mathcal F(W_{\lambda'})\subset\mathcal F(W_0).
$$
在 $T(u)\eta$ 上，第一项有有限绝对一阶矩。末项用 $T(-u)e^{itK_0}T(u)=T((e^{-t}-1)u)e^{itK_0}$ 作相同的积分和差商，得绝对一阶矩有限，且 $K_0[T(u)\eta]=K_0[\eta]+uP_0[\eta]$。对标准代数的包含 $D_1\subset D_2$，Tomita 图包含给 $(s+\Delta_1)^{-1}\le(s+\Delta_2)^{-1}$。积分 $0<s<1$ 得 $\log(1+\Delta_1^{-1})\le\log(1+\Delta_2^{-1})$。对对易代数反用得 $\log(1+\Delta_2)\le\log(1+\Delta_1)$。因此中项也有有限绝对一阶矩，模读数按包含不减。代入 (Ax3) 后
$$
 \begin{aligned}
  \lambda'Q_0[T(u)\eta]&\le\lambda Q_0[\eta]+uP_0[\eta],\\
  \sqrt{Q_0[T(u)\eta]}&\le\sqrt{Q_0[\eta]}+|u|\sqrt{P_0[\eta]} .
 \end{aligned}
 \tag{Ax4}
$$
第二行由第一行除以 $\lambda'$ 后对 $\lambda>0$ 取下确界得到。零项按极限读取。由 $JP_0J=P_0$、$JQ_0J=Q_0$、$JK_0J=-K_0$，对 $J\eta$ 用正向估计便覆盖 $u<0$。

设 $\xi$ 是 Poincaré 光滑向量，且属于某个有界开区的真空 Tomita 图，亦即局部算子和其伴随的真空像同时逼近 $\xi$ 和某个 $\xi^\sharp$。沿 $q,v$ 先后平移将开区送入一只 $W_{\lambda_0}$。在平移后的向量上，Tomita 图控制 $\log(1+\Delta)$，外楔推进的光滑性控制 $\log(1+\Delta^{-1})$。故 $Q_0$ 的矩有限。撤去 $v$ 平移用强对易，撤去 $q$ 平移用 (Ax4)。任取标架和锥尖可先对向量及局部图作逆变换。因
$$
 C(c)=T(-1/c)W_c
   =\{0<t-z<1/c,\ z+t>x^2/(t-z)\},
$$
全部常数剖面 $C(c)$ 的模对数在 $\xi$ 上都有有限绝对一阶矩。

#### 同区真空向量与轴平均

先把所需的磁向量放回物理网。对紧凸片 $D$ 和包含它的任一开半面，取[凸片提升](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/pulserow/convex.md)的半面同构。用[标准楔的有序词](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/action/pair.md)和[整向量](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/fixed/entire.md)取得磁楔对偶，见[两份相反楔](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/fixed/edge.md)中标准楔对偶的一步。半面同构的像与磁投影对易且限制为原磁作用。若一个算子属于所有这些磁楔的交，任意两只法向不反向的半面外都有共同小开盒。两份提升对小开盒代数对易且真空像相同，由开盒循环性相同。法向反向时插入第三只半面。共同提升与 $D$ 外每个紧内矩形上的物理算子对易，因为矩形和 $D$ 可严格线性分离。由[开盘留隙对偶及其发展式 (1)、(2)](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/armmotion/boost.md)，在两只盘间插入有界格形，按[远端因子](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/pulserow/far.md)去掉无穷远因子，可把提升放入任一留正余量的外盘。严格紧内双锥可先搬至该标架再搬回。对生成代数取弱闭包，限制是正规表示，真空分离保证忠实。这给[连通开区压缩 (4)](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/fixed/lift.md)中所需的同区包含。此步只用留正余量的开盘。

记
$$
 O(a,b)=\{(t,y):|y|<\min(a+t,b-t)\},\qquad
 M(a,b)=\overline{\mathcal F(O(a,b))_{\rm sa}\Omega}^{\,\mathbb R}.
$$
这里 $M(a,b)$ 是物理空间中的标准实子空间。由[整向量与局部磁代数](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/fixed/entire.md)，同区形式自伴磁词的真空实闭包 $E_{\rm mag}(a,b)$ 等于相应磁指数代数的自伴真空实闭包。对有界代表取提升的自伴部分即可，故 $E_{\rm mag}(a,b)\subset M(a,b)$。取标准实空间 $E$ 的读数
$$
 k_E(\xi)=-\frac1{2\pi}\langle\xi,\log\Delta_E\,\xi\rangle .
$$
内积取第二槽线性。即使 $E$ 只在小的复闭包内标准，也能用[双槽图投影](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/equality/mean.md)比较。赋直和两槽权 $s,1$，将 $(\xi/s,0)$ 投到 $\{(u+iv,u-iv):u,v\in E\}$，第一投影分量是 $(s+\Delta_E)^{-1}\xi$。对 $E\subset M$，两图投影之差的平方范数关于 $s>0$ 的积分为 $2\pi(k_M-k_E)$。在公共实向量上 $\|\Delta_E^{1/2}\xi\|=\|\xi\|$，故读数负部由 Tomita 图控制，Jensen 不等式给 $k_E(\xi)\ge0$。以下用此单调性及固定实空间上的下半连续性。

现取局部实向量 $\xi\in M(R_0,R_0)$，对物理 Poincaré 群光滑，置 $\mathcal E=\langle\xi,H\xi\rangle$。固定 $a,Y>R_0$，过去尖端在 $(-a,0)$。对
$$
 0<d<t,\quad t+d<1/(a+R_0)
$$
取 $0<\mu<t-d<t+d<M_*<1/(a+R_0)$。以过去尖端为坐标原点，常数角表 $M_*$ 给出时长 $1/M_*$ 的轴双锥，包含原局部区。Tomita 图给模对数的正部矩，外楔推进在光滑向量上的绝对一阶矩控制负部，所有常数截锥用 (Ax2) 至 (Ax4)。

由[有界逆剖面的模等式](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/fixed/ceiling.md)及[二次剖面的裁剪极限 (2)、(7)](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/fixed/height.md)，在 $\mu\le\ell\le M_*$ 的连续圆周表上有有限反单调读数 $k(\ell)$，且
$$
 k(\ell)+k(\ell')=k(\ell\vee\ell')+k(\ell\wedge\ell').
 \tag{Ax5}
$$
具体把 $n(y)=(2y,y^2-1)/(1+y^2)$ 代入 $(1+y^2)\ell(n(y))$，先按共同常数上盖裁剪，再送上盖到无穷。用射线式和类空薄图传播去掉有界表的高度，用圆盘四角取得两侧改动的加性。四角模酉在零点作矩阵元差商，有限矩使交叉增量为 $o(|t|)$。两块抛物线的比较将实际双锥读数与其裁剪极限相连。因此 $\ell(n)=t-p\cdot n$ 给到达 $(-a,0)+(t,p)/(t^2-|p|^2)$ 的真实双锥，排序途中一般剖面只取裁剪得到的标量。

取 $m\ge2$ 个等距方向 $n_j$，同时考虑 $\ell_j(n)=t-dn_j\cdot n$。这只双锥含在楔
$$
 u+n_j\cdot y>-a,\qquad u-n_j\cdot y<1/(t+d)-a
$$
中。两光坐标分别用过去、未来尖端控制。故由楔模几何，
$$
 k(\ell_j)\le\langle\xi,(B_{n_j}+aP_{+,n_j}
                  +(1/(t+d)-a)P_{-,n_j})\xi\rangle ,
$$
其中 $B_n$ 是原点推进生成元，$P_{\pm,n}$ 分别生成 $u\pm n\cdot y$ 的正向单位平移。$\sum n_j=0$ 使推进平均为零，两平移生成元平均各为 $H/2$，于是 $\sum_j k(\ell_j)/m\le\mathcal E/(2(t+d))$。

用有限次逐点最大最小把这些表降序排列，排序前后各表读数之和由 (Ax5) 保持。任一圆弧所含等距点数与弧占比乘 $m$ 相差至多二，故第 $j$ 表同常数 $t+d\cos(\pi j/m)$ 的一致距离至多 $Cd/m$。由反单调性用上下平移该常数的读数夹住。常数读数在这条带内有界单调，只有可数多个跳点，故按 $j/m$ 作阶梯函数后用支配收敛得
$$
 \frac1\pi\int_0^\pi k_{M(a,\,1/(t+d\cos v)-a)}(\xi)\,dv
                  \le \frac{\mathcal E}{2(t+d)} .
$$
取 $d=1/(2(a+Y))$，送 $t\downarrow d$。轴读数随未来尖端单调，极限只可能在可数个 $b$ 上有歧义。由非负性及 Fatou，令 $b=2(a+Y)/(1+\cos v)-a$，得
$$
 \boxed{\displaystyle
  \int_Y^\infty k_{M(a,b)}(\xi)
         \frac{\sqrt{a+Y}\,db}{\pi(a+b)\sqrt{b-Y}}
           \le\frac{a+Y}{2}\mathcal E .}
 \tag{Ax6}
$$
此处[角排序](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/equality/angle.md)只用有限次排序和切楔，全部方向共用 (Ax5) 的一张表。

对第一实分量磁场取实时间光滑紧支窗 $f$，支于 $(-R,R)$，先在空间用实光滑近似单位核。固定 $a,Y>R$ 后选 $R<R_0<\min(a,Y)$，充分窄时所有测试都在 $O(R_0,R_0)$ 内。其真空像属于上述实空间，且对物理群光滑，因群在磁空间上限制为原几何作用，微分落在测试上。正频率谱支于闭未来锥，时间轴谱在 $[0,L]$ 内的质量随 $L$ 至多多项式增长，故空间核缩点时向量和 $H^{1/2}$ 像均范数收敛。先对每个 $b>Y$ 应用实图下半连续，再以 Fatou 得 (Ax6) 对轴窗 $\xi_f$ 成立。左边还可换为 $E_{\rm mag}(a,b)$ 的读数。同理每个实光滑窗只要紧支于 $(-a,b)$，其轴真空向量便在 $M(a,b)$。

#### 任意幂上界下的带试验

此处单列磁场及应力迹共用的计算。设一个实标量的时间轴真空向量为 $\xi_f$，正频轴谱为 $\sigma$，约定 $\widehat f(\omega)=\int f(u)e^{i\omega u}\,du$。假定对某个 $q>0$，
$$
 \|\xi_f\|^2=\int_0^\infty|\widehat f(\omega)|^2\,d\sigma(\omega),
 \qquad d\sigma(\omega)\le C\omega^{q-1}\,d\omega .
 \tag{Ax7}
$$
每个支在 $(-a,b)$ 内的实光滑紧支窗都给 $M(a,b)$ 内的实向量。每个实偶窗对所有严格大于其支撑半径的 $a,Y$ 满足 (Ax6)。在 $L^2(d\sigma)$ 中把 Fourier 窗认成轴真空向量，可先对复窗作等距延拓。实时间复测试的 Fourier 像稠密，因为与全部像正交的谱向量所乘的测度是温和分布，逆变换为零。

取任意实偶 $g\in C_c^\infty(\mathbb R)$，置 $g_s(u)=e^{-s}g(e^{-s}u)$。定义
$$
 G_g(s)=e^{qs}\int_0^\infty|\widehat g(e^s\omega)|^2\,d\sigma(\omega).
$$
把任意阶 $(q+y\partial_y)$ 作用在 $|\widehat g(y)|^2$ 上再按 $y=e^s\omega$ 换元，(Ax7) 给 $G_g$ 及每阶导数的全轴界。下面证明有一个与 $q$ 及场无关的非负可积函数 $K$，使 $s\mapsto\int K(u)G_g(s+u)\,du$ 凸。

固定 $s$，令 $f=g_s$，支在 $(-R,R)$，$a,Y>R$，$b>Y$。按[轴上试轨道](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/fixed/axis.md)及[应力迹的解析曲线](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/pairsector/flat.md)，记
$$
 r(u)=\frac{a+u}{b-u},\qquad
 m_z(u)=\frac{bzr(u)-a}{1+zr(u)},\qquad z=e^\zeta.
$$
在 $0<\Im\zeta<\pi$ 中取
$$
 \begin{aligned}
 X(\zeta,\omega)&=\int f(u)m_z'(u)^{q/2}e^{i\omega m_z(u)}\,du,\\
 m_z'(u)^{q/2}
    &=\big[(a+b)r'(u)\big]^{q/2}e^{q\zeta/2}(1+e^\zeta r(u))^{-q}.
 \end{aligned}
 \tag{Ax8}
$$
撇号表示 $u$ 导数。末项的底数辐角取在 $(0,\pi)$。对实 $t$，$m_{e^t}$ 保持 $(-a,b)$ 且导数为正。换元给实光滑紧支轴窗，权为 $f(u)m'_{e^t}(u)^{q/2-1}$ 在新坐标的表示，故 $X(t)\in M(a,b)$，$X(0)=\xi_f$。

先在 $\omega^{q-1}d\omega$ 上计算开带内积。指数向量的核为 $\Gamma(q)[-i(w-\overline{w'})]^{-q}$，括号在右半面。分式变换 $\psi(w)=(bw-a)/(1+w)$ 满足
$$
 \psi(w)-\overline{\psi(w')}
   =\frac{(a+b)(w-\overline{w'})}{(1+w)(1+\overline{w'})}.
$$
两槽各自乘 $\psi'$ 的 $q/2$ 次幂，核保持。一般实幂时先在 $w=w'$ 上检查正值，离开对角后两表达之比连续，局部常值且定义域连通，故相位一致。因此 (Ax8) 的全部 Gram 等于把 $m_z$ 换成 $zr$ 后的 Gram。后一曲线为
$$
 e^{q\zeta/2}\int_0^\infty h(y)e^{i\omega z y}\,dy,\qquad
 h(r(u))=f(u)r'(u)^{q/2-1}.
$$
$h$ 实光滑且紧支于正半轴。对任意整数 $j\ge0$ 分部积分，绝对值至多 $C_{a,b,f,j}|z|^{q/2}(1+|z|\omega)^{-j}$，给闭带局部强连续。底边和顶边的范数相同，因 $h$ 实，且在各自边上由换元 $y=|z|\omega$ 得范数恒定。在带内，按同一换元，齐次谱的范数平方仅依赖 $\Im\zeta$。全纯向量的范数平方次调和，故它是该变量的凸函数，整个闭带都受两边共同值控制。这一步的边界等式只用于齐次比较谱。由 Gram 等式，(Ax8) 在开带点对的距离也相同，因而强连续延至闭带，包含上边极点落在支撑内的情形。底边原点给共同的界 $\|\widehat f\|_{L^2(\omega^{q-1}d\omega)}$，故界可独立于 $a,b$。开带全纯由紧内正虚部及指数衰减得到。用 (Ax7) 的有界嵌入，实际谱空间的曲线满足同样的闭带条件。在零点附近底边对 $t$ 的两次微分也可在谱范数中进行，变量替换后的实窗及其导数有共同紧支和各阶测试界。

令 $N_s=\|\xi_f\|^2$，$\mathcal E_s=\int\omega|\widehat f(\omega)|^2d\sigma$，$V(u)=\partial_t m_{e^t}(u)|_{t=0}$。有
$$
 \begin{aligned}
 V(u)&=\frac{ab+(b-a)u-u^2}{a+b},\\
 X'(0,\omega)&=\int f(u)\left(\tfrac q2 V'(u)+i\omega V(u)\right)e^{i\omega u}\,du,\\
 \Im\langle X(0),X'(0)\rangle
     &=\frac{ab}{a+b}\mathcal E_s+O_{f,q}((a+b)^{-1}).
 \end{aligned}
 \tag{Ax9}
$$
确实 $\widehat f$ 实，$u f$ 的变换纯虚，故速度中一次项和导数权中常数项对虚部均为零。余项由 (Ax7) 和测试的快速衰减控制。用[模能量带下界 (1)](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/modular/strip.md)，将两个边界项保留，得
$$
 \begin{aligned}
 k_{M(a,b)}(\xi_f)\ge {}&
   \Im\langle X(0),X'(0)\rangle\\
 &+\frac1{2\pi}\operatorname{pv}\int_{\mathbb R}
                  \frac{N_s-\|X(t)\|^2}{4\sinh^2(t/2)}\,dt\\
 &+\frac1{2\pi}\int_{\mathbb R}
                  \frac{N_s-\|X(t+i\pi)\|^2}{4\cosh^2(t/2)}\,dt .
 \end{aligned}
 \tag{Ax10}
$$
在 (Ax6) 令 $c=(a+Y)/(a+b)$，权变为反正弦概率 $d\gamma=dc/(\pi\sqrt{c(1-c)})$。因 $\int c\,d\gamma=1/2$，
$$
 \frac{a+Y}2-\int\frac{ab}{a+b}\,d\gamma
       =\frac{Y^2}{2(a+Y)}.
$$
故 (Ax10) 末两项之和对 $d\gamma$ 的平均上界趋于零。以下固定 $Y$，先送 $a\to\infty$。

写 $z=\pm e^t$，将共同实平移 $m_z(0)$ 从平方范数中消去，有
$$
 m_z(u)-m_z(0)=\frac{zu}{C_z(C_z+D_z u)},\qquad
 C_z=\frac{az+b}{a+b},\quad D_z=\frac{z-1}{a+b}.
$$
对固定 $c,t$，$C_z\to1-c+cz$，$D_z\to0$。除每个 $c$ 对应的一个上边参数外，充分大的 $a$ 使 $1+zr(u)$ 在支撑上严格同号。上边相位为 $e^{i\pi q/2}$ 或 $e^{-i\pi q/2}$，在整窗上相同。去平移后相位坐标收敛到 $zu/(1-c+cz)^2$。实窗在负频率的 Fourier 值取共轭。对 $u$ 分部积分控制尾部，因而
$$
 v=\log\frac{|z|}{(1-c+cz)^2},\qquad
 \|X\|^2\longrightarrow
     e^{qv}\int|\widehat g(e^{s+v}\omega)|^2d\sigma(\omega)
     = e^{-qs} G_g(s+v).
 \tag{Ax11}
$$
在底边 $|t|\le1$ 上，$C_z$ 在 $1,z$ 之间，$|D_z|\le C/(a+Y)$。充分大的 $a$ 使 $|C_z+D_z u|$ 有共同严格正下界，去平移的坐标及其前两阶 $t$ 导数在支撑上一致有界，$u$ 导数 $z/(C_z+D_z u)^2$ 有共同正下界。将 $t$ 导数带出的频率幂用 $u$ 分部积分吸收，底边平方范数的二阶导数一致有界。配对 $t,-t$ 后分子为 $O(t^2)$。底边其余处和顶边用共同范数界，故可以对 $c,t$ 一起作支配收敛。

#### 零漂移和正核

把以下两份测度按 (Ax11) 的 $v$ 合并推前，去掉零点，记为 $\rho$，
$$
 \frac{d\gamma(c)\,dt}{4\sinh^2(t/2)}\quad (z=e^t),\qquad
 \frac{d\gamma(c)\,dt}{4\cosh^2(t/2)}\quad (z=-e^t).
$$
按 $h=(z-1)/(1-c+cz)$ 换元。对固定 $0<c<1$，两边合成整实轴上的 $dh/h^2$，因为 $dh=dz/(1-c+cz)^2$，原权即 $|dz|/(z-1)^2$。逆式是 $z=(1+(1-c)h)/(1-ch)$，从而
$$
 v=\log|1+(1-c)h|+\log|1-ch|.
$$
对任何 $d\in\mathbb R$ 有
$$
 \operatorname{pv}\int_{\mathbb R}\frac{\log|1+dh|}{h^2}\,dh=0,\qquad
 \int_{\mathbb R}\frac{\log^2|1+dh|}{h^2}\,dh=C_2|d|,\qquad 0<C_2<\infty .
 \tag{Ax12}
$$
第一式在 $d\ne0$ 时于零点和 $-1/d$ 对称挖口，分部积分，边项在零点两侧相消，另一口的差为 $O(\epsilon|\log\epsilon|)$。余项是 $d/h-d^2/(1+dh)$，各自的全轴主值为零。第二式由缩放得到，在零点用线性展开，在 $-1$ 用对数平方可积，在无穷远用 $h^{-2}$。$h=t+O(t^2)$ 在底边对 $c$ 一致，故对称截断的主值不变。还可直接用 $v=(1-2c)t+O(t^2)$ 将小口两边配对，余项一致可积。于是 $v$ 的合并主值为零，且 $0<\int v^2d\rho<\infty$。每个非空实开区间均有正质量，因为每个固定 $0<c<1$ 的 $h>1/c$ 上，连续的 $v$ 从负无穷取到正无穷。

在 (Ax10) 的边界极限中扣去这一份零漂移，将差反号并乘 $2\pi e^{qs}$，得到
$$
 \int [G_g(s+v)-G_g(s)-vG_g'(s)]\,d\rho(v)\ge0 .
 \tag{Ax13}
$$
令
$$
 K(u)=\int_{\{uv>0,\ |v|>|u|\}}(|v|-|u|)\,d\rho(v),\qquad
 B_g(s)=\int_{\mathbb R}K(u)G_g(s+u)\,du .
$$
$K$ 在零点的取值任意。按非负积分 $\int K=\frac12\int v^2d\rho(v)$，其值有限且正。对 $v>0$ 用 $\int_0^v(v-u)G_g''(s+u)\,du$，对 $v<0$ 用 $\int_v^0(u-v)G_g''(s+u)\,du$，即得
$$
 B_g''(s)=\int [G_g(s+v)-G_g(s)-vG_g'(s)]\,d\rho(v)\ge0 .
 \tag{Ax14}
$$
二阶导数的统一上界给绝对可积性，保证换序和微分。$B_g$ 在整条实轴有界且凸，因而是常数。带试验中的 $q/2$ 是所选解析权，全程只用 (Ax6)、(Ax7) 和底边实局部性。

#### 在闭包中选出一个共形场

对方差单位聚点 $\Phi$，记实分量的分离二点为 $\delta_{ij}k_\Phi(r)$。这里取[连续检验的二点比较 (2)](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/fixed/continuous.md)及其前面的无接触结论。由[普通增长和二荷区间比较](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/aperture/drift.md)及[全尺度两核比较](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/aperture/history.md)，存在固定 $1<p<3/2$ 使
$$
 k_\Phi(1)\asymp1,\qquad
 c_0\,t/r\le k_\Phi(r)/k_\Phi(t)\le C_0(t/r)^p\qquad(0<r\le t).
 \tag{Ax15}
$$
在任一固定物理盒内，格胞延拓的二点由 $C(1+|x-y|^{-p})$ 控制，配对支配给所有阶均无额外接触质量。场律收敛时可先用分离小球平均读二点，再由径向单调和极限连续性夹逼任一正距离的点值。

取 $\epsilon_j\downarrow0$。在整实轴上取 $s_j$ 使 $\log k_P(e^s)-\epsilon_js^2$ 最大，存在性由 (Ax15) 的两向线性上界。令 $q_j=-2\epsilon_j s_j$，则
$$
 \log\frac{k_P(e^{s_j+u})}{k_P(e^{s_j})}
       \le -q_j u+\epsilon_j u^2\qquad(u\in\mathbb R).
$$
代 $u=1,-1$，由 (Ax15) 得 $q_j$ 有界。按[单位方差场的紧性](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/normalization.md)取子列 $q_j\to q$、$S_{s_j}P\to Q$。比值中重作归一的因子相消，正距二点收敛给
$$
             k_Q(e^u)\le k_Q(1)e^{-qu}\qquad(u\in\mathbb R).
 \tag{Ax16}
$$
对 $u\to+\infty$ 用 (Ax15) 的远端下界 $C^{-1}e^{-pu}$，对 $u\to-\infty$ 用近端下界 $C^{-1}e^{-u}$，得 $1\le q\le p$。由 (Ax1)，$Q$ 有自己的平静实现，因而可在它的网上用 (Ax6)。

按[时间轴谱公式](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/fixed/axis.md)，第一实分量有 $k_Q(r)=\int_0^\infty e^{-r\omega}m_Q(\omega)\,d\omega$，其中 $m_Q(\omega)$ 是正质量平方谱在 $[0,\omega^2]$ 上的质量乘常数，故非减。对 $\omega>0$ 有
$$
 e^{-2}\omega m_Q(\omega)
 \le \int_\omega^{2\omega}e^{-E/\omega}m_Q(E)\,dE
 \le k_Q(1/\omega)\le k_Q(1)\omega^q .
$$
这给 (Ax7)。对所有实偶 $g$ 用 (Ax14)。可取 $\widehat g_j\to e^{-|\omega|/2}$ 于 $L^2(\omega^{q-1}d\omega)$ 的正半轴。先在频率侧取实偶光滑紧支逼近，零附近质量有限，两端误差可任意小。再将每份实偶 Schwartz 逆变换乘逐次放大的光滑偶截断，截断误差在 Schwartz 拓扑下趋零。对任意频率窗 $h$ 有
$$
 e^{qs}\int |h(e^s\omega)|^2\,d\sigma_Q(\omega)
             \le C\int_0^\infty |h(y)|^2 y^{q-1}\,dy .
$$
对平方范数差用 Cauchy 不等式，得到 $G_{g_j}$ 在整轴上一致收敛于 $G(s)=e^{qs}k_Q(e^s)$。于是 $B(s)=\int K(u)G(s+u)\,du$ 仍有界凸，必为常数。对 $G$ 直接微分 Laplace 公式，$j=0,1,2$ 阶导数皆由 $C\int_0^\infty(1+y^2)e^{-y}y^{q-1}\,dy$ 控制，故仍有 (Ax14) 的二阶恒等式。

由 (Ax16)，$G$ 在零点达到全局最大值，$G'(0)=0$。于是
$$
 0=B''(0)=\int [G(v)-G(0)]\,d\rho(v),\qquad G(v)\le G(0).
$$
被积项连续，$\rho$ 给每个非空开区间正质量，故 $G$ 恒为 $k_Q(1)$。这在 $Q$ 上给出纯幂二点 $k_Q(r)=k_Q(1)r^{-q}$。对任一非零均值的实光滑紧支偶窗，(Ax6) 换成 $E_{\rm mag}$ 的版本正满足[全词单窗判据 (1)](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/fixed/word.md)，误差为零。其输入是无接触、$\Delta_Q=q/2\in[1/2,3/4)$ 及同一窗在所有相关双锥中的上界。该判据把一次模轨道取等传给全磁词，给出 $Q$ 的所有磁矩共形和 $S_uQ=Q$。在 $q=1$ 时使用该判据的调和分支会给出自由高斯场，与同盒四阶亏损矛盾。因此 $1<q\le p$。

#### 原场的应力迹和时间轴谱

回到 $P$ 的同一物理网。下列应力输入用于任一磁聚点 $\Phi$。从[磁聚点的二阶插入](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/pairsector/sensor.md)、[刚性运动的有限表公式](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/pairsector/chain.md)、[无散 Ward 式](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/pairsector/shear.md)及[局部代表](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/pairsector/germ.md)取对称无迹部分 $T^0$。无散 Ward 式给分离处 $\int\partial_iw_j T^0_{ij}=0$ 对全部无散 $w$ 成立。取 $w_j=\partial_k f$、$w_k=-\partial_jf$，其余分量为零，实时间延拓给其散度 $V_j=\partial^iT^0_{ij}$ 满足闭性 $\partial_kV_j=\partial_jV_k$，[三次能量界](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/pulse/critical.md)和[空间圆盘平均](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/pulse/disk.md)使[实时间原函数](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/pulse/trace.md)可用。即沿射线积分 $u^j V_j(x-ru)$，再以积分为一的实光滑紧支函数 $\chi$ 平均 $u$。具体令
$$
 \Theta_R(x)=\int \chi(u)\int_0^R u^j V_j(x-ru)\,dr\,d^3u .
$$
闭性给 $\partial_k\Theta_R=V_k-\int\chi(u)V_k(x-Ru)\,d^3u$。在双侧留隙 $a$ 的板上，后项分部积分把一次导数转给 $\chi$，付 $R^{-1}$，再用空间平均得到 $C a^{-3}R^{-1}(a/R)^\delta$，$R\ge a$。同理射线平均的尾付 $C a^{-3}\int_R^\infty (a/r)^\delta dr/r$。因此热板按算子范数收敛。再把原函数与尺度 $L$ 的光滑平均配对，分 $0<r<L$ 和 $r\ge L$，首段把微分转给尺度 $L$ 的平均窗，末段用前式，合计 $O(a^{-3}(a/L)^\delta)$。所以原函数在无穷远平均为零。两种窗给相同梯度，它们的差为常数，此平均使差为零。得到
$$
 \partial_j\Theta=V_j,\qquad
 T_{ij}=T^0_{ij}-\eta_{ij}\Theta,\qquad
 \partial^i T_{ij}=0,\qquad \theta=\operatorname{tr}T=-3\Theta .
$$
$\eta=\operatorname{diag}(-1,1,1)$。这些构造使用共同能量光滑域、镜奇预测、分离的真实小盒磁矩和正热隙转移。球面读数取[尖锥的条件投影](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/pairsector/cusp.md)及[标量迹的球面原函数](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/pairsector/primitive.md)，面芽的配对由[整面与局部记录](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/fixed/sheet.md)和[平面芽的磁乘子](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/comparison/germ.md)辨认。

用[跨场尺度与连续性 (6)](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/pairsector/orbit.md)，记 $H_0$ 为磁时间生成元，$\sigma_\Phi^\theta$ 为迹真空正谱推至时间轴的测度。$\theta$ 的单点热板尺度为三，归一磁场乘子在这份内部单态的尺度换元中消去，故
$$
 \begin{aligned}
 A(\Phi)&=\|e^{-H_0/2}\theta(0)\Omega\|^2,\\
 \int_0^\infty e^{-r\omega}\,d\sigma_\Phi^\theta(\omega)
             &=r^{-6}A(S_{\log r}\Phi),\qquad r>0 .
 \end{aligned}
 \tag{Ax17}
$$
$A$ 在磁聚点紧集上连续有界，因留出固定正热隙的板及其伴随随场律强连续。取 $r=1/L$ 得 $\sigma_\Phi^\theta([0,L])\le e L^6\sup A$，故零点无原子。实标量正谱的 Lorentz 不变性把闭未来锥除原点外的测度分解为各质量面上 $d^2p/(2\sqrt{m^2+|p|^2})$ 的正混合，包含零质量开锥。极坐标令 $\omega=\sqrt{m^2+|p|^2}$，每一面推前为 $\pi\mathbf1_{\omega>m}d\omega$。混合后密度 $m_\Phi^\theta$ 非减。于是
$$
 Lm_\Phi^\theta(L)\le \sigma_\Phi^\theta([L,2L])\le C(2L)^6,\qquad
             d\sigma_\Phi^\theta(\omega)\le C'\omega^5d\omega .
 \tag{Ax18}
$$
这里谱分解只在真空正频率上作，离点 Laplace 公式不涉及欧氏原点的延拓。

对实光滑紧支时空测试 $f$，按[同区从属 (2)](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/pulse/domain.md)，$B=\overline{\theta(f)|_{\mathcal D_\infty}}$ 在相同区域内从属，且闭对称。$E_n=\mathbf1_{[0,n]}(|B|)$ 给局部有界 $B E_n$，在真空上 $BE_n\Omega\to B\Omega$，$(BE_n)^*\Omega=E_nB^*\Omega\to B\Omega$。取自伴部分再用上述同区提升，得 $\theta(f)\Omega$ 属于相应物理实闭空间。标量协变使群微分作用在测试上，故仍为 Poincaré 光滑向量。由 (Ax18)、正谱锥和窗的衰减，空间核缩到零点时在 $H^{1/2}$ 图范数中收敛。固定双锥先留余量，以实图读数的下半连续性和 Fatou 引理得 (Ax6) 对 $P$ 的迹轴窗成立，所有紧支于 $(-a,b)$ 内的变形实窗也在 $M(a,b)$。这给 $q=6$ 时的全部带试验条件。

#### 从所选场的零值回到原场

先在已经共形的 $Q$ 上用[迹判据 (7)](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/pairsector/orbit.md)中由共形到零值的一向。为列明依赖，取该场的球反射空间。[球面代表 (1)](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/pairsector/germ.md)给 $T^0$ 在任一严格内球中的同一个径向态，因各份代表与球外全部磁读数配对相同。球反射不等式将普通 $L^2$ 逼近传入径向范数。由[跨场伸缩 (4)](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/pairsector/shear.md)和真代表的相容性，它有能量三、自旋二，空间中心反演偶，且为内部单态。

对紧支于单位球内的有界磁读数取内部单态和空间反演奇投影，所得态记为 $\psi$。缩小 $r$ 倍与球反演像配对，得 $\int r^E\,d\mu_\psi(E)$。由[原格镜奇增益](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/oddgain/mirror.md)此量至多为 $C_\psi r^{2+\epsilon}$，其中 $\epsilon>0$ 可固定。因 $r^E\ge r^2$ 于 $[0,2]$，按 $r\downarrow0$ 得 $\mu_\psi([0,2])=0$。稠密性把此结论传给整个空间奇、内部单态扇区。[截能共形生成元](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/stress/radial.md)将该自旋二态的每个降算子像送到此扇区的能量二处，故降算子全为零。能量三的自旋二初级态由[短化关系](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/stress/diagonal.md)有零散度。这给全部分离外测上的 $\nabla\Theta=0$，热隙三次上界在热隙送无穷时排掉常数，故 $A(Q)=0$。球反射只在已由磁窗判据取得的 $Q$ 上使用。

由 (Ax18)，在 $P$ 上取 $q=6$，对任意实偶光滑紧支窗 $g$，(Ax14) 使 $B_g$ 为常数。令 $\nu_s$ 为 $e^{6s}\sigma_P^\theta$ 经 $\omega\mapsto e^s\omega$ 的推前。则
$$
  d\nu_s(y)\le C y^5\,dy,\qquad
  G_g(s)=\int|\widehat g(y)|^2d\nu_s(y),\qquad
  \int e^{-y}d\nu_s(y)=A(S_sP).
 \tag{Ax19}
$$
用选出 $Q$ 的同一列 $s_j$。固定 $u$ 后，$S_{s_j+u}P\to S_uQ=Q$。由 (Ax17) 的连续性，(Ax19) 末项在 $s=s_j+u$ 上趋零。对任意 $L>0$，
$$
 0\le G_g(s_j+u)\le
       e^L\|\widehat g\|_\infty^2 A(S_{s_j+u}P)
            +C\int_L^\infty|\widehat g(y)|^2y^5\,dy .
$$
先送 $j$ 再送 $L$，得每个固定 $u$ 上 $G_g(s_j+u)\to0$。由 $K\in L^1$ 和 $G_g$ 的整轴界，
$$
                  B_g(s)=\lim_j B_g(s_j)=0\qquad(s\in\mathbb R).
$$
若 $G_g$ 在某一段严格正，取 $K$ 有正质量的一只短区间，平移到该段内即得矛盾。故 $G_g\equiv0$。固定一份均值非零的实偶窗，其 Fourier 变换整且零点离散，(Ax18) 又给绝对连续性。因此 $G_g(0)=0$ 迫使 $\sigma_P^\theta=0$，进而 $A(P)=0$。

最后对 $P$ 用[同一迹判据 (2)、(4)、(7)](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/pairsector/orbit.md)的另一向。先投任意有限能带，热因子单射给涂抹迹消去真空。对与涂抹支撑类空分离的小球中磁多项式用共同域局域性，移迹到真空，稠密性及形式伴随消去全部分离迹配对。以 $F$ 表 $m$ 个互离磁点的乘积，磁矩记作 $M_F$。记单磁腿的球面径向系数为 $\kappa_P(r)$，则
$$
 r^3\langle\theta(x_j+rn)F\rangle
         =r\kappa_P'(r)M_F+O_F(r^\zeta)
$$
对某个 $\zeta>0$ 成立。取一份非零二点配对，积分 $|r\kappa_P'(r)|\lesssim r^\zeta$ 得 $\kappa_P(0+)$ 存在。对 $w(x)=x$ 和 $w(x)=2(l\cdot x)x-|x|^2l$，在全部磁点周围挖去同半径小球。按守恒式，外球项由 $O_F(|x|^{-4-\zeta})$ 消失，体项是 $\operatorname{div}w/3$ 乘迹，亦为零。内球常速度由平移 Ward 式给 $w(x_j)\cdot\partial_{x_j}M_F$。对一次速度，临近项的径向收缩为 $\kappa_P(r)n\,M_F/r^3$。由 $\int_{S^2}n_i n_j\,d\Omega=(4\pi/3)\delta_{ij}$，按挖孔的负法向，得到 $-4\pi \kappa_P(r)M_F\operatorname{div}w(x_j)/3$。二次余项含 $r^2$，乘面积 $4\pi r^2$ 与应力界 $O_F(r^{-3})$ 后趋零。令 $r\downarrow0$，
$$
 \sum_{j=1}^m\left(w(x_j)\cdot\partial_{x_j}
         +\Delta_P\,\frac{\operatorname{div}w(x_j)}{3}\right)M_F=0,
      \qquad \Delta_P=-4\pi\kappa_P(0+).
 \tag{Ax20}
$$
于是膨胀和特殊共形两份 Ward 式同时成立。在两点上积分确定纯幂指数，由 (Ax15) 与同盒四阶亏损得 $1/2<\Delta_P<3/4$。沿任一不穿过极点的特殊共形流 $x_j(\tau)$，(Ax20) 使
$$
 \prod_j\exp\!\left(\Delta_P\int_0^\tau
               \frac{\operatorname{div}w(x_j(t))}{3}\,dt\right)
                         M_F\bigl(x_1(\tau),\ldots,x_m(\tau)\bigr)
$$
恒定。特殊共形参数可在三维中绕开把任一给定点送往无穷的有限个参数，沿参数路径分成有限小段。特殊共形子群按参数相加，每一小段都给一次 (Ax20) 的积分。再合并平移、旋转、反射，得到全部分离磁矩共形。配对支配排去碰撞集质量，每个紧支磁窗的偶矩有高斯矩上盖，故联合矩确定其场律。重作方差归一后 $S_sP=P$ 对全部实 $s$ 成立。

在整个传递中，场之间只需伸缩时的磁二点比及正热隙下连续的 $A$。同一物理网的要求落实在每一份场内的射线与四角两式。

### 固定开角的端帽匹配

**数学候选，待复核。** 在[回路的分割与两处接点](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/secant/loop.md)中，把实际圆帽和双肩比较时先固定一个正开角。其后的换角只在两份双肩之间进行。这样实际圆帽所需的常数可以依赖开角。(10) 只用原格上的局部估计。从 (11) 到 (12) 还要用平静列上的 (7) 至 (9) 及其双半径推论。

#### 两处接点的读数

设 $N=e^s$，$r=Ne^t$，取相互独立的 $t,\kappa$。前者有紧支的 $C^2$ 概率密度，后者在 $[\kappa_0,\kappa_1]\subset(1,2)$ 有有界概率密度。令 $e^t$ 的支撑落在 $[\rho_-,\rho_+]$，$\rho_+<\kappa_0\rho_-$。记
$$
 R=\kappa r,\qquad d=R+r,\qquad X_o=R+2r,\qquad \ell=\pi/8 .
$$
长度以格步计。$T_\psi$ 是半径 $d$、圆心角 $\psi$ 的弧的开 $r$ 邻域。记 $h_D$ 为半径 $r$ 的圆盘根增量，$h_\psi(\theta)$ 为 $T_\psi$ 活动端半圆上的根增量，由内圈切点向外圈切点量角。所有读数用[共同转角和格胞平移](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/modular/mean.md)。

沿用[两种力](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/secant/join.md)的局部图形。从左向右先走半径 $r$ 的凸弧，在接点后续半径 $R$ 的反弧或半径 $X_o$ 的凸弧，两头各接切向射线，取全图下方。两开角同为 $b$。记第一段从接点回量 $\theta$ 处的根增量分别为 $p_b^-(\theta),p_b^+(\theta)$。记 $C_J(s)=1+\int_J E_1(s+v)\,dv$，$J$ 是固定紧区间。对充分大的固定 $K$、每一充分小的固定 $b>0$、$Kb\le\psi\le4\ell$ 和 $0<a<c b$，所需的比较为
$$
 \mathbb E_{t,\kappa}\left[r^2\int_0^a\sin\theta
   \big(|h_\psi(\theta)-p_b^-(\theta)|
       +|h_\psi(\pi-\theta)-p_b^+(\theta)|\big)\,d\theta\right]
       \le C_b a\,C_{J_b}(s) .
 \tag{10}
$$
$C_b,J_b$ 可在小角的任意正紧段上共同选取。沿 $s=s_i$，由 $E_1\le F_{v_k}$，在 (7) 固定一档，再用卷积核在紧段上有正下界，故 $C_{J_b}(s_i)$ 有共同上界。

#### 固定两个端点和两条切线

把两份图形在接点和切向对齐。记 $\tau=-1$ 时 $y=R$，$\tau=1$ 时 $y=X_o$。在前弧上从接点退 $u$，在后弧上从接点进 $v$，其中
$$
 |u-b/2|\le c_0 b,\qquad
 L=\begin{cases}3b/4&(\tau=1),\\ b/8&(\tau=-1),\end{cases}
 \qquad v=\tau(L-u).
$$
把左端点放在原点，对 $n_\gamma=(\sin\gamma,\cos\gamma)$，两端法向是 $n_0,n_L$，从左端到右端的位移为
$$
 w=r(n_u-n_0)+\tau y(n_L-n_u).
$$
对每个 $u$，$(r,y)\mapsto w$ 的绝对行列式为 $4\sin(u/2)\sin(v/2)\sin(L/2)\asymp b^3$。固定 $w$ 后有
$$
 r'(n_u-n_0)+\tau y'(n_L-n_u)=-(r-\tau y)n'_u,\qquad
 r'(1-\cos u)=\tau y'(1-\cos v).
$$
只要窗中有一点落在试验范围，由 $|r'|+|y'|\lesssim (r+y)/b$ 积分，取 $c_0$ 充分小，整个窗都有 $r,y,|r-\tau y|\asymp N$。由两式得 $|r'|,|y'|\asymp N/b$，各自符号不变。两弧在法向 $n_\gamma$ 的速度分别为 $r'(1-\cos\gamma)$ 和 $\tau y'(1-\cos(\gamma-L))$。两段同向扫过，所读的 $\gamma=u-\theta$ 处速率至少为 $c bN$。

以下用除以 $N$ 的物理坐标。取 $\lambda=c_1 b$，先按半径比选充分小的 $c_1$，再令 $b$ 充分小。写 $(H,k)=w/N$，有 $H\asymp b$。在框 $(-4\lambda,H+4\lambda)\times(-8\lambda,8\lambda)$ 内，两份图形均由同一张图 $z=f_u(x)$ 截出下侧。确实 $u,v$ 到 $0,b$ 的余量均为 $b$ 的固定正倍数，够两端弧各多伸出 $4\lambda$。后端帽距接点至少为 $c'\psi$，另一侧圆边有固定正距。图上 $|f_u|\lesssim bH\ll\lambda$，斜率为 $O(b)$。

#### 整条扫带的条件信息

记框内最低图下方为 $D_0$、最高图上方为 $E_0$，两图之间只取 $0<x<H$ 的部分为 $Y_0$。其余全放进 $P_0$，包括两头外延的图差和框外。在大纯盒中按格点进入 $Y_0$ 的顺序读取，必要时颠倒 $u$ 的方向。每个根处两份条件都包含 $D_0$ 和前驱，都排除 $E_0$ 和后继。由条件熵反单调性及弱单调性，两读数的绝对差至多为给定下侧和前驱的增量加上给定上侧和后继的增量。按进入面积积分，整条带只付
$$
 S(D_0Y_0)-S(D_0)+S(E_0Y_0)-S(E_0)=I(Y_0:P_0\mid D_0).
$$
这里用[有序通过](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/modular/tent.md)和[无限轮廓的互补增量](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/modular/complement.md)。两弧的并列进入可按[滑动接点的换元](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/secant/slide.md)排除。固定一个非零格位移后，两圆与平移像的交点随参数走过分段光滑曲线，圆重合另删零测转角。外延图差全在 $P_0$，毋须给它们排序。

两层包络 $g_-,g_+$ 各是一份窗端的双弧，接点一阶相切，斜率 $O(b)$，一阶导数的 Lipschitz 常数在物理单位共同有界。端点位置和切向相同，故在 $0<x<H$ 有
$$
 0\le g_+(x)-g_-(x)\le C\min(x,H-x)^2,\qquad H\asymp b.
$$
取左半段的区间 $(d,2d)$，$d=2^{-j-2}H$，$j\ge0$，右半段用这些区间的镜像。每段等分为固定 $m$ 片，$m$ 取得使下述框都不触顶底。按从左至右加入。以子段中点 $x_0$ 和高度 $g_-(x_0)$ 为中心，取 $R=3d/(5m)$。框在 $0<x<H$ 内，$P_0$ 全在框外。原条件在子段左侧直到 $g_+$，在右侧直到 $g_-$，分界落在中央区内。中央图在子段内取 $g_-$，其余处取当时的条件分界。给中央带半高 $C d^2$，足以覆盖该子段的扫带，故相对高度为 $O_m(d)$。把框外的条件并给 $P_0$，再补齐框外。带内已有的条件并入第一端，随后把测试补成整条中央带。两次均由链式和非负性给出上界，框内带外余下的条件正是 (W1) 的下侧。$b$ 充分小时 $|g|\le R/2$，两肩满足 (W1)，故取 $\chi=3/128$，每笔按 (W1) 付 $C_m d^\chi$。在固定格距可先把两端各留一枚余段，先读左余段，最后读右余段，以单点上界按格点数支付，余段缩到零时这两笔消失。因而
$$
   \big\langle I(Y_0:P_0\mid D_0)\big\rangle
       \le C\sum_{j\ge0}(2^{-j}H)^\chi\le C H^\chi .
$$
回到原单位，所读 $r^2\sin\theta\,d\theta\,du$ 至多为实际面积元 $r|r'|(1-\cos(u-\theta))\,d\theta\,du$ 的 $C a/b$ 倍。$dt\,d\kappa$ 的密度换到 $dr\,dy$ 后为 $O(N^{-2})$，$w$ 落在边长 $O(bN),O(b^2N)$ 的矩形内，面积同换元的 $b^{-3}N^{-2}$ 相消。对 $u$ 平均另除以 $2c_0 b$。用整带信息控制所读部分，得到 (10)。前面的几何换元共付 $O(a/b^2)$，整条扫带的费用是 $O(b^\chi)$。因此 (10) 的右端还可取成 $C_b a$。

#### 回路的精确分割

令 $\mathcal F(\psi)=S(T_\psi)$。取相差 $\pi$ 的两只角长 $4\ell$ 的短管 $U,V$，环 $R<|z|<X_o$ 剩下的两只缺口为 $B,C$，外圆以外记为 $Z_{X_o}$。定义
$$
 \begin{aligned}
 J_0&=I(U:V)+I(D_R:Z_{X_o})-I(B:C\mid UV),\\
 \delta_j&=2\mathcal F(j\ell)-\mathcal F((j-1)\ell)-\mathcal F((j+1)\ell),\\
 J&=J_0-2\sum_{j=4}^{11}(12-j)\delta_j .
 \end{aligned}
$$
由 $\arcsin(r/d)<\pi/4$，至 $12\ell$ 的管均无回接。补任一缺口得角长 $12\ell$ 的管，补两只得整环。$\delta_j$ 是给定中段管后两端各延长 $\ell$ 的新增片之间的条件信息。用纯性读出外部项，展开四熵并按相邻差求和，得
$$
 D(R)+D(X_o)=2[\mathcal F(12\ell)-\mathcal F(4\ell)]+J_0
            =16[\mathcal F(4\ell)-\mathcal F(3\ell)]+J .
$$
因此 $J$ 的上界只需两对正距区域的互信息，在给定的半径比下有共同常数。

记 $g=Y-X$，$h_\psi^-(\theta)=h_\psi(\theta)$，$h_\psi^+(\theta)=h_\psi(\pi-\theta)$。取 $\mathbb E_\psi$ 为 $[3\ell,4\ell]$ 的均值，令
$$
 \begin{aligned}
 D_a^\pm(\psi)&=r^2\int_0^a\sin\theta\,[h_D-h_\psi^\pm(\theta)]\,d\theta,\\
 P_a&=2\pi(d/r)\mathbb E_\psi\,r^2\int_a^{\pi-a}
                     \sin\theta\,[h_D-h_\psi(\theta)]\,d\theta\ge0 .
 \end{aligned}
$$
管包含端盘，故各被积差非负。端半圆的法速为 $d\sin\theta$，因而 $\mathcal F'(\psi)=dr\int_0^\pi\sin\theta\,h_\psi(\theta)\,d\theta$ 几乎处处成立，且可积分还原。由 $2r^2h_D=rs_*+g(\log r)$、$16\ell=2\pi$ 和 $R+X_o=2d$，得[精确分割式 (2)](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/secant/loop.md)
$$
 D_*(R)+D_*(X_o)
    =J-P_a+2\pi(d/r)\,[g(\log r)-\mathbb E_\psi(D_a^-+D_a^+)] .
 \tag{11}
$$
记 $j_i,p_{i,a}$ 分别为 $s=s_i$ 时 $J,P_a$ 对 $t,\kappa$ 的期望。下文要推出
$$
 \lim_{a\downarrow0}\limsup_i |j_i-p_{i,a}-2m_i|=0 .
 \tag{12}
$$

#### 只读双肩的一段

在 $D_a^\pm$ 中以 $p_b^\pm$ 代替 $h_\psi^\pm$ 得 $J_a^\pm(b)$，再把第二臂换成水平射线得共同的 $B_{a,b}$。由[两种力的式 (1)](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/secant/join.md)、[反号作功](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/modular/fillet.md)和[同号作功](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/secant/slide.md)，对 $0<2a\le b$ 有
$$
 \begin{aligned}
 J_a^-(b)&=B_{a,b}+r I_b(r,R)-T_b^-,
 &0\le T_b^-&\le\frac b{\tan(a/2)}W_b(r,R),\\
 J_a^+(b)&=B_{a,b}-r F^+_{b,b}(r,X_o)+T_b^+,
 &0\le T_b^+&\le\frac b{\tan(a/2)}W^+_{b,b}(r,X_o).
 \end{aligned}
 \tag{13}
$$
这里 $I_b=F^-_{b,b}$，$W_b$ 即异号作功 $W^-_b$。余项是左弧余段及其切向射线的贡献，均依赖 $a$。两种号各用包含关系定符号，再在 $\phi\ge a$ 用 $\sin\phi/(1-\cos\phi)\le1/\tan(a/2)$。

以下在同一份读数中省略 $g$ 的自变量时取 $g(\log r)$。对孤立肩，用[同盘两段](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/secant/join.md)及[孤立肩的正弦积分](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/secant/loop.md)得
$$
 \begin{aligned}
 \max\{0,r F^+_{b,b}(r,r)-bW^+_{b,b}(r,r)/\tan(a/2)\}
       &\le B_{a,b}\le B_{a,2a},\\
 B_{a,2a}-g/2&=\cos a\,[r F^+_{a,a}(r,r)-g/2].
 \end{aligned}
$$
第一行用孤立肩随开角增大而缩小，且两弧同半径的同号图仍包含整盘，故可留下同号力的首段。末式中两段各转 $a$ 恰为总开角 $2a$ 的孤立肩，把正弦权改从另一端量，用 $\sin(a-\phi)=\sin a\cos\phi-\cos a\sin\phi$ 即得。余弦乘整个差。

以下取 $s=s_i$，故 $N=e^{s_i}$。凡写 $O_I$ 和 $\lesssim_I$ 的窗估计，均先固定 $k$，再对 $i$ 取上极限。角在 $\epsilon_k$ 的固定正紧倍数段内，记 $\eta_k=e_k^{1/3}$。在包含 $\log(r/N),\log(R/N),\log(X_o/N)$ 的固定紧区间 $I$ 上，(8)、(9) 与[同号割线](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/secant/slide.md)给出
$$
 \begin{aligned}
 \sup_{[u,v]\subset I}\left|\int_u^v G_b(Ne^t)\,dt\right|&\lesssim_I\eta_k,\\
 \int_I|r F^+_{b,b}(r,r)-(g(\log r)-G_b(r))/2|\,dt&\lesssim_I e_k .
 \end{aligned}
$$
为说明这里的角求和，置 $q_c=\int_I(G_c-G_{2c})(Ne^t)\,dt$。若 $2b>\epsilon_k$，先回退有界档。由 (9) 同时对所有 $j$ 取界，
$$
 q_{4b}+\sum_{j\ge0}2^{-j}q_{2^{-j}b}
   \lesssim_I e_k\Big(1+\sum_{j\ge0}2^{-j(1-p)}\Big)
   \lesssim_I e_k .
$$
这里先在同一列的每个窗用幂平均控制加权和，最后取上极限。按割线式 (6)、(8) 得同号力的上述积分误差和 $\int_I W^+_{b,b}(r,r)\,dt\lesssim_I e_k$，第二半径取 $X_o$ 也成立。故只要 $a,b$ 都在这一倍数段中且 $2a\le b$，对每个子区间 $I'\subset I$ 有
$$
 \left|\int_{I'} (B_{a,b}-g/2)\,dt\right|\lesssim_I\eta_k .
$$
对原函数作一次分部积分即可用固定的 $C^1$ 时间权。特别对 $b\le b'\le 2b$，取 $a=b/2$ 将两角相减，$B_{a,b}-B_{a,b'}\ge0$，故 $\int_I|B_{b/2,b}-B_{b/2,b'}|\,dt\lesssim_I\eta_k$。这一处只用了 $G_b$ 的有号积分。

#### 相邻角的比较

现在允许 $0<a\le b/2$ 任意小。写 $\Delta$ 为 $b'=2b$ 的读数减 $b$ 的读数。同号图两段同时缩小，故 $|\Delta J_a^+|\le|\Delta J_{b/2}^+|$。反号时先只增加右开角。混合图的根增量 $p^-_{b,b'}$ 不大于两个端点的增量。由右侧变化引起的 $J_a^-$ 增量非负，把左侧读数扩到整条左弧和射线，由水平力式得到上界
$$
 r\,[F^-_{b,b'}(r,R)-I_b(r,R)]\le r\Delta I_b(r,R).
$$
末步用力对左角的单调性。随后增加左开角，使 $J_a^-$ 减小。两次单向差的绝对值都随截角 $a$ 不减，在 $b/2$ 处把两份绝对值之和写成两倍的上升量减去有号总差，即有
$$
 |\Delta J_a^-|\le|\Delta J_{b/2}^-|+2r\Delta I_b(r,R).
$$

在 $b/2$ 处使用 (13)，作功的系数均有共同上界。写 $U_b(r,R)=[D_*(r)+D_*(R)]/2+\pi d I_b(r,R)$，有 $\pi d\Delta I_b=\Delta U_b\ge0$。同号项按[割线式 (1)、(5) 至 (8)](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/secant/slide.md)，用上节的
$$
 2\pi d F^+_{b,b}(r,X_o)=D_*(X_o)-D_*(r)+O_I(\eta_k)
$$
在两角相减，先消去同一份圆盘差。具体地，将 $F^+_{b,b}$ 换成总开角 $b$ 的分角均力 $\Phi_b$，按上面的 $q_c$ 和式误差为 $O_I(e_k)$。割线式 (1) 给
$$
 2\pi d\Phi_b(r,X_o)
 =\pi\int_{\log r}^{\log X_o}(g(x)-G_b(e^x))\,dx .
$$
第一项是圆盘差，第二项使用子区间有号估计。取 $b$ 在 $[w,2w]$ 上均匀，整段在 $\epsilon_k$ 的固定正紧倍数内。由 $W_b(r,R)\le W_b(r,r)$ 和 (7)，这一档的反号作功积分至多付 $C e_k$。势差则用 $M_b(r,R)\le U_b(r,R)\le 2M_{2b}(r,R)-M_b(r,R)$。两端分别用上节双半径推论，$\mathbb E_b|U_b-m_i|+\mathbb E_b|U_{2b}-m_i|$ 至多付 $C\eta_k$。因此
$$
 \limsup_i\mathbb E_b\mathbb E_{t,\kappa}
        (|\Delta J_a^+|+|\Delta J_a^-|)\le C\eta_k .
 \tag{14}
$$
常数对所有 $0<a\le w/2$ 共同可用。这里允许 $b/2$ 和 $2b$ 各多占一段固定角比。

#### 先作有限次换角

固定充分小的 $u>0$，再取 $0<a\ll u$。取 $b_0$ 在 $[u,2u]$ 均匀，令 $b_j=2^{-j}b_0$，取 $n$ 使 $2a\le2^{-n}u<4a$。在 (11) 中先用 (10) 换为 $J_a^\pm(b_0)$，两端共付 $C_u a$。再按 (14) 逐次换到 $b_n$。把每个 $[w,2w]$ 按 $w\le\epsilon_k<e^{16}w$ 分配，各 $k$ 只用有界次。固定 $u,a$ 后先取 $i$ 的上极限，此时总共只有有限次比较。总误差至多
$$
 C_u a+C\sum_{k\ge k(u)}e_k^{1/3},\qquad k(u)\longrightarrow\infty
                                 \quad(u\downarrow0).
$$

末角 $2a\le b_n<8a$，(13) 的余项系数有界。孤立肩的有号估计使 $2B_{a,b_n}$ 与 $g$ 在标签均值下抵消，乘子 $d/r=1+\kappa$ 与 $t$ 无关。故在所列误差及末档 $O(\eta_k)$ 内，$j_i-p_{i,a}$ 等于
$$
 \mathbb E_{t,\kappa,b_n}
 \left[D_*(R)+D_*(X_o)+2\pi d I_{b_n}(r,R)
                             -2\pi d F^+_{b_n,b_n}(r,X_o)\right].
$$
再用同号割线，$D_*(X_o)-D_*(r)$ 正好消去，余下 $2U_{b_n}(r,R)$。按末角取均值后，它与 $2m_i$ 的差同样只付末档 $O(\eta_k)$。先令 $a\downarrow0$ 再令 $u\downarrow0$ 即得 (12)。这里只恢复先取格距极限、再缩实际截角的比较。

### 平静列的短弧试验

**数学候选，待复核。** 在[短弧试验](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/selection/pressure.md)中，直臂的误差仍由角带控制，弯臂改为只扫一只两端半圆的平直管。取上节的紧标签，固定 $0<a<\pi/2$。本节的局部估计允许 $\kappa$ 在 $(1/2,2)$ 的任一固定紧区间。

#### 从直臂到短弧

依[直臂公式 (2)](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/modular/sweep.md)，$J_w(r,\theta)$ 为同一前端的盘与向后延长 $wr$ 的平直管的根增量差乘 $2r^2\sin\theta$，$0<\theta<\pi/2$。它随 $w$ 不减。从 $J_\infty$ 减去 $J_w$ 后，在 $w\in[0,h]$ 和整个角区上积分再除以 $h$，得到 $F_h$。给定固定紧时间区间 $I$，记 $I_i=s_i+I$。把 $h$ 夹在相邻两档 $v_k$ 之间，由凹性和 (8) 得
$$
 \lim_{h\downarrow0}\limsup_i\left|\int_{I_i}(F_h-X)\,dx\right|=0 .
$$
令 $Y^{>\eta}=\int_\eta^{\pi/2}J_\infty\,d\theta$，其中 $0<\eta<a$。以 $L_{\eta,2h}$ 记 $F_{2h}$ 中来自 $0<\theta<\eta$ 的部分。将 $J_\infty-J_h$ 降到臂长 $[h,2h]$ 上的均值，继而把被减项的角下限改为零。再用[半径变分的下界](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/modular/angle.md)，有
$$
 \begin{aligned}
 \int_a^{\pi/2} J_h\,d\theta
     &\le Y^{>\eta}-2F_{2h}+F_h+2L_{\eta,2h},\\
 Y^{>\eta}&\le G_{2\eta}+(1+2\eta)X+4\mathcal U_{4\eta}.
 \end{aligned}
$$
在 $I_i$ 上积分。固定 $h$，以 $\mathbf1_{\theta<\eta}\le\min(1,\eta/\theta)$ 用 (B) 前的三段估计。由 (7) 窗口内的平滑费用有界，故 $L_{\eta,2h}$ 的积分上极限为 $O_{I,h}(\eta^{3/200})$。对 $2\eta$ 选其对应的角档，(8)、(9) 后的有号积分界和单肩估计给出 $\limsup_{\eta\downarrow0}\limsup_i\int_{I_i}(Y^{>\eta}-X)\le0$。现在才送 $h\downarrow0$，得到
$$
 \lim_{h\downarrow0}\limsup_i
 \int_{I_i}\int_a^{\pi/2}J_h(e^x,\theta)\,d\theta\,dx=0 .
 \tag{15}
$$

要将此式移到弧管，即证
$$
 \lim_{h\downarrow0}\limsup_i\sup_{0<u\le2h}
 \mathbb E_{t,\kappa}\, r^2\int_a^{\pi-a}
       \sin\theta\,[h_D-h_u(\theta)]\,d\theta=0 .
 \tag{16}
$$
以下在物理坐标中置 $\rho=e^t$，$d_0=(1+\kappa)\rho$，前端盘 $D_\rho$ 共用切点，圆心为 $(0,-\rho)$。取固定 $0<\delta\ll\rho_-$，再取 $h$ 足够小。令
$$
 L_\rho=D_\rho+[-\delta,0]e_1,\qquad W=(-Kh,0)\times(0,Kh^2).
$$
有 $D_\rho\subset T_u\subset L_\rho\cup W$，且活动前弧不变，$0<u\le 2h$。移动圆心为 $(-d_0\sin v,-\rho+A)$，$A=d_0(1-\cos v)$，$0\le v\le u$。在移动盘内 $y\le A$。当 $x\ge0$，到移动圆心的距离平方减去到初始圆心的距离平方为
$$
 2d_0 x\sin v+2A(d_0-\rho-y)\ge0.
$$
当 $x<-\delta$，改减到平直管左端圆心的距离平方，得到至少 $(\delta-d_0\sin v)^2-2A(\rho+A)>0$。中间段 $-\delta\le x<0$ 内，$-2\rho<y\le0$ 属平直管，$y>0$ 时 $(x+d_0\sin v)^2\le2\rho A$，故在 $W$ 中。$K$ 只依赖紧标签。

于是 $h_D-h_u\le h_D-h(L_\rho)+h(L_\rho)-h(L_\rho W)$。第一项对两半弧分别用 (15)，按反射及单调性把相对臂长增至 $\delta/\rho_-$。第二项沿 $\rho$ 递增扫过，保留前弧角 $[a,\pi-a]$，法速至少 $1-\cos a$，其余进入点均给非负差。放置平均下按[格点进入的次序](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/main/research/ising-to-o-n/work/xy-cft/modular/column.md)累加，面积换元给 $N^2$，恰好配上 $r^2=N^2\rho^2$ 中的格距因子。除了只依赖标签和 $a$ 的常数，只须控制
$$
 \left\langle I(W:L_{\rho_+}\setminus L_{\rho_-}\mid L_{\rho_-})\right\rangle .
 \tag{17}
$$

#### 薄带的局部用法

沿用 (W1) 的框 $Q$、带 $T$、下侧余片 $D$，$Z=Q^c$ 含全部纯化。若 $E\subset T$，$B\subset Z$，当前条件 $C$ 在 $Q$ 内含 $D$，且只多出 $T$ 内部分点，则
$$
 I(E:B\mid C)\le I(T:Z\mid D).
$$
先将 $C\setminus Q$ 移至 $B$，再把留在 $T$ 内的条件移至 $E$，每步是链式及非负性。最后扩大两测试端。固定格距逐份成立，共同转角、格胞相位不动，故可在一次放置平均下同时支付多次这种比较。取 $\chi=3/128$。

这里 $W$ 与所有平直管不交，整个运动只有有限格点。令 $h\ll b_0\ll\min(\delta,\rho_-)$，例如先固定 $\delta$ 再取 $b_0=\sqrt h$。在 $(-b_0,b_0)^2$ 中，上沿为
$$
 f_\rho(x)=
 \begin{cases}
 0 & x\le0,\\
 -\rho+\sqrt{\rho^2-x^2} & x>0 .
 \end{cases}
$$
因此这里的增量全在 $0<x<b_0$ 的 $f_{\rho_-}$ 和 $f_{\rho_+}$ 之间。

* 先加入这个方框外的增量。以原点为中心用上述比较和 (W1)，框尺度 $R=b_0/12$，图为 $f_{\rho_-}$，$W$ 在中央带内，付 $C(h^2/b_0)^\chi$。
* 再按从远至近把 $u<x<2u$ 内的增量加入，$u=2^{-j-1}b_0$，$j\ge0$。以 $(3u/2,0)$ 为中心，$R=3u/5$，整个框在 $x>0$。框内原条件的上沿在 $x<2u$ 为 $f_{\rho_-}$，在 $x>2u$ 为 $f_{\rho_+}$，因为更远的增量已全部加入。跳点 $2u$ 在中央区，左右两肩都是真圆。纵向的框虽高，只要 $b_0$ 取得足够小，仍不触平直管底面。归一后图高 $O(u)$，两肩的一阶及 Lipschitz 常数一致有界。当前增量在中央宽 $C u^2$ 的带内，$W$ 在框外。由上述比较和 (W1) 付 $C u^\chi$。

固定格距和放置时，含有新格点的档数有限，求和再平均或用非负收敛均可。合得 (17) 的上盖 $C[(h^2/b_0)^\chi+b_0^\chi]$。于是固定 $a,\delta$ 先送格距再送 $h$，最后送 $\delta$，由 (15) 得 (16)。

### 逐聚点共形与热环

* [磁核的局部检验](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Rigid/Pair/Ward.lean)（`f6156492`）由一条探针实现列上的高偶阶局部 Ward 检验，给出该聚点的实测指数、齐次性和分离核的共形性。两对磁偶极的上下界先确定轴向二点幂律。还须验证原格 Ward 检验。
* [等价的反演检验](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Rigid/Neutral/Primary.lean)（`9a06f82ed`）只在半径乘积为一的构型上比较中性磁核。每个聚点需要任意高的阶数。[整数构型判据](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Rigid/Neutral/Grid/Compare.lean)（`76765df62`）说明，对匹配的整数表 $X,Y$，若每个 $ε>0$ 下沿全部充分大整数倍率都有 $G(Y)≤(1+ε)G(X)$，便足以验证该阶。[一对偶极](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Rigid/Neutral/Grid/Pair.lean)（`ecbff0292`）已证，高阶比较待补。
* [加热质量下界](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Thermal/Reheat/Probe/Positive.lean)（`8a979cb3f`）从热键恢复、输运、局部检验和 `Probe.Experiment` 推出。实验需要在同一加热极限的原列上同时给出 Kelvin 读数和两列谱测量。
* [热谱的有限读数](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Thermal/Reheat/Reconstruction/Moment/Physical.lean)（`e262d0be`）给出 `Input.of_probes`，仍须证明物理探针的谱比较与红外重构。热环排除还需要原格磁盘实现、分支比较和反射投影恢复。此处未假定唯一性、完整共形极限或已定标的应力。

### 能量三的局部检验

[对称磁层](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Uniqueness/Rank/Radial/Symmetric.lean)（`78e8a2433`）给出实际磁径向空间中内部 $O(2)$ 与立方群同时不变的能量三重数。在热键恢复 `Bond.Recovers` 和已证的标准柱界下，重数在开稠密集上局部恒定。各聚点可分别选取径向分解。[两个轴向读数](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Uniqueness/Rank/Radial/Kernel/Normalize.lean)控制磁单位和维数，[磁词配对](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Uniqueness/Rank/Radial/Gram.lean)给出所有整数热步的连续矩阵元。[内部不变性检验](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Uniqueness/Rank/Radial/Spin/Detection.lean)用向量自身的颜色系数构造测试，再作[立方群平均](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Uniqueness/Rank/Radial/Cube/Average.lean)。此处没有将后裔从能量三的子空间中删去。

[单点性](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Uniqueness/Cubic.lean)（`aed206c3`）和[共形与常数定标的联合结论](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/ConformalFieldTheory/Cubic.lean)（`7aa8f4a2`）已通过严格构建和三公理检查。这里的 `CubicInput` 允许任选聚点集中的一个非空开集。只在其中磁重数局部恒定的点上检验底能恰好为三的非磁荷。选择定理给出全部非零实探针的单点性。联合结论还使用同一组见证上的 `StressReadings`。

* [重数](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Uniqueness/Rank/Window.lean)由一个有限磁窗的 Gram 秩与作用一次平移算子后的 Gram 秩之差给出。两个秩同时局部恒定的点含一个稠密开集。[磁探针入口](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Uniqueness/Rank/Probe.lean)只使用热算子各次幂的标量读数与对能量三的检测。
* [两源试验](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Thermal/Ring/Detector/Source.lean)（`dd9529aa`）固定一条真实格距列，先送格距，再收点宽，最后移远端。磁场奇异性分别在每个物理环带上检验。还要给出正的两源配对、转角误差、近远端估计和严格的衰减指数差。[局部预测](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Thermal/Ring/Detector/Prediction.lean)由热键恢复、标准柱界和单模板输运给出。
* [温带增长](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Thermal/Length/Remote/Final.lean)（`db347ea9`）在标准柱界下归约到二进峰处的单根估计 `Peaks`。每个峰只需检验充分大的有限体积。[变温复返](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Thermal/Length/Return/NoPlateau.lean)处理此前的平坦区间假设。这两个前提均已由上述临界柱界与温带峰值定理消去。

这些归约仍须从原格构造热键恢复、受热场与单模板输运，验证真实磁探针的谱窗和两源试验，并在相同开集上建立解析坐标。下面保留另一条有限能带选择入口。

### 条件总装

[选择定理](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Uniqueness/Physical.lean)（`c555d236`）与[联合结论](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/ConformalFieldTheory/Calibrated.lean)（`559ce643`）已严格编译。以下入口均保留了尚待证明的前提。

1. `SelectionInput.singleton` 只要在一个非零实探针上建立输入，就能给出任意非零实探针的单点性。先在实际聚点中取磁性三次空间维数最小的一份。对该点上底能不大于三的每个非磁荷，分别检验一条实现列。热环反证和有限能带的比较给出该点附近的磁重数不变。选择使用同一份场上的局部解析坐标。
2. [`of_selection`](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/ConformalFieldTheory/Selection.lean) 直接使用热键恢复中已有的全阶共形核，在实分量单位下给出 C 及所有竞争单位的分类。恢复假设中的核与原探针律可差一个正实倍数。这里仍须从模型得到那份径向数据。另有[原格 Ward 等价式](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/ConformalFieldTheory/Measured.lean)（`69f943d0`），在单点性之外只在一条预先指定的格距列上测试，不用先给伸缩指数。
3. [总定理的等价判据](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/ConformalFieldTheory/Complete.lean)（`90c33c304`）使用与步骤二相同的单位、向量场、联合分布与核。由 `critical_iff_joint`，给定任一临界自由态及原格场，完整总定理等价于同一组见证上的共形磁极限和竞争极限分类。由 `critical_iff_probe`，也可从一个非零实探针的单点性和 `HasPatch` 入手。应力构造不再另需实测前提，见[应力记录](stress.md)。

### 热环的实际比较

- [四荷比较](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Thermal/Exclusion/Fourth.lean)（`1670c38a`）逐格应用于两色键表。每种颜色各取正负两种符号。四条贯穿在两端都通过质量检验时，八次幂代价由同一磁窗的四荷配对支付。
- [单端](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Thermal/Exclusion/Delete/Single.lean)（`41402ace`）在缺号时恢复一刀。[双端](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Thermal/Ring/Normalize.lean)（`1bffd1f8`）把变温的归一系数转为中带中的反向权重。两者共用临界两壁的上界。
- [剂量放大](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Thermal/Ring/Dose.lean)和[环带衰减](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Thermal/Ring/Decay.lean)在单位剂量的质量正下界下适用于移动剂量，温度留在阈值的一半至阈值即可。只需在无界的一组实剂量上有一个端点读数消失，端点与子滤子都可以依赖剂量。
- [带荷试验](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Thermal/Ring/Obstruction.lean)（`b55ccd25`）仍需在实际聚点上准备几何支撑、两源配对、两侧磁窗检测、两壁临界上界及近端的热键展开。谱与受热实现列始终来自同一聚点。

以上入口的公理检查只有 `propext`、`Classical.choice`、`Quot.sound`。其余原格输入，包括标准柱曲率、温带相对增长、受热红外与局部磁选择，仍在推进。

### 已证的磁场归约

- [单探针与局部反演判据](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/ConformalFieldTheory/Criterion.lean)将带完整分类的 C 等价为任意一只固定非零实探针的单点性和一份有伸缩律的非零子列极限上的局部反演。子列允许另取单位。[单位变换](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/ConformalFieldTheory/Assembly.lean)用 $\sqrt 2$ 由复场单位转到每个实分量的二点系数一，端点为 $1/2<\Delta<3/4$。
- [分离读数](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Magnetic.lean)在单份聚点上给出移动互离格点核及其连续性。[聚点识别](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Separate.lean)只需方差探针归一和全体互离实磁矩。[紧支积分](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Compact/Representation.lean)给出任意重叠窗在无接触二点下的公式。[联合律](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Transformation/Vector/Conformal.lean)从共形核得到同一向量场的相似变换和反演律。
- [单聚点 Ward 判据](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/ConformalFieldTheory/Single.lean)在给定伸缩协变的聚点上把反演检验降至每个四阶及以上偶数词的一处时间方向恒等式。混色词保留原次序。[总装](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/ConformalFieldTheory/Joint.lean)从单点性、局部反演和同一份场的常数定标应力构造得到全部共用见证。

### 单点性

**下列两项已核，各自列出尚待证明的前提。**

* [根梯度的单射性](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Relative/Packet/Low/Result.lean)（`6bd88fd18a`）。在任一聚点的驻定字母律上，根梯度为零的居中势在能量不超过三的每一层读数为零，没有另外的前提。
* [低能磁向量的消去](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Network/Height/Cubic.lean)（`5d921160c`）。对原格上的任意输入，减去能量不超过三的磁读数以后，外盒预测放大 $B$ 倍时至多为 $B^{-(3+6\delta)}$ 倍。前提是原点附近的带号预测估计 `Origin.Middle`，以及非磁部分的衰减 `Hidden`，两者都待证。

[选择入口](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Uniqueness/Probe.lean)从以下三组估计得到探针单位下的全格距联合矩收敛，并推出其它非零实探针的单点性。任意实格距聚点都可在[严格递增的整数格长](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Uniqueness/Selection.lean)上实现。

1. [解析漂移](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Analytic.lean)与[实际一步](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Selection/Path.lean)把单点邻域内的二次增益转成路长控制，并用首次离开法确定聚点。速度比较常数可以依赖到访列。还需从实际壁预测构造有限维坐标、驻定参照和局部力场，并验证沿真实步的相对误差。
2. [热键](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Thermal/Unit.lean)在各磁聚点有自身的倍率极限时给出全整数列的热单位增长。[真实轴向质量](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Thermal/Mass.lean)已得指数率公式与温度单调性。[热环](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Thermal/Exclusion.lean)在固定剂量比较和单壁消失下排除低非磁荷。[五段交叉证书](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Thermal/Crossing.lean)已通过内核计算。仍需从物理谱和原格热键读出倍率、构造实际带荷试验。
3. [同一偶极的两个幂界](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Thermal/Positive/Control.lean)在假设有零缩放质量列时给出矛盾。临界及受热场的同列紧性已经证明。还需落实变温场的红外首线、共同壁上盖、热标记及同阶消去。

[角势与平方速度](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Global/Result.lean)的归约保留了实际角表、相邻角度输运及峰宽。共形步骤尚缺实际角势的构造和取等时的单腿投影判别。强源曲率和各尺度盒和增长分别在 Current、Scaling.Record 中推进。以下按原题批次保留早先的记录。

## 固定版本

题面取 `constructive-qft--comparator@05dfa3adc480116a0ee90434f7c92ae1ccf74996` 的 `QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Challenge.lean`，任务入口取 [5cb4ab4b](https://github.com/TheorySwampland/three-dimensional-o-n-model--lean/blob/5cb4ab4b/research/xy-cft/ENTRY.md)。数学来源为 [ddcdecfa 的归一化与唯一性](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/ddcdecfaf71cca2b2dc1d7171638d3cada91c177/research/ising-to-o-n/work/xy-cft/normalization.md#L3-L46)及其实际引用。以下模块相对 [Scaling](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/)。

沿用 `Critical/Definition/Lattice.lean` 的 `IsLatticeField` 和 `NonGaussian/Definition.lean` 的 XY 定义。[共用定义](../../../ONModel3D/QuantumFieldTheory/SpinField/Definition/Scaling.lean)按题面顺序引入 `OrthogonalLaw`、`Scales` 和 `Reconstructs`。[本题定义](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Definition.lean)仅映射导入。

## 全列判据

[Criterion.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Criterion.lean) 的 `full_limit_iff` 已证明全部合取项。固定自由磁化率阈值的同一个全格自由态，格距取所有正实数，探针可变号。未假设阈值相等、全列收敛或共形性。

* `Lattice` 与 `Compact` 将含格胞体积的原场乘以 `varianceUnit`。用 `Mesh.Input.arbitrary_mesh` 在每列中同时抽取场律与混合矩。盒单位下的探针范数在细格距上一致有界且远离零，从而原场探针范数最终为正，方差单位下的每个聚点均非退化。
* `Continuity` 与 `Countable` 对任意向量 Schwartz 测试和有界连续实函数应用介值定理。若两个聚点给出不同读数，其间整个开区间均为聚点读数。由一维投影确定联合场律。
* `Multiplier`、`Ratio`、`Cluster` 与 `Full` 处理任意正单位。乘子逃向无穷时逆向换元违背单位方差，趋零时极限退化。单位方差确定正倍数，原列极限由任意子列再抽取判据恢复。粗格距的可积性单独用格点场的连续性保证。

原生 Lean 单文件严格增量检查通过。用冻结题面的完整类型作 `example`，证明项为 `full_limit_iff ν S hν hS p hp`。原生 `statement` 返回来源 `ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Criterion`、指纹 `2420ac718a1116bf`，无未注册证明洞。含私有导入的闭包不含 `Challenge`，公理只有 `propext`、`Classical.choice`、`Quot.sound`。未运行 Comparator。

## 条件推论

[Result.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Result.lean) 的 `scaling_of_full_limit` 已证明全部合取项。只假设在某一正单位下存在非零全弱极限。结论统一使用任意给定的非零实探针。

* `Dilation` 在同一场上换格距，得到所有 $r>0$ 的范数比极限。以 `UniqueCFT.exists_rpow_of_positive_scale_ratios` 确定指数，强对偶上的推前给出伸缩律。
* `Exponent` 使用二进格距对数差的 Cesàro 极限、格胞体积和盒单位比较，得到 $\log_2 X_{2^n}/n\to 3-2\Delta$。上界取 `Decay.Planar.boundary_power`，下界取下节的 `frequently_lower`，合得 $1/2<\Delta\le3/4$。
* `Transfer` 用自由态唯一性将 `NonGaussian.exists_non_gaussian_xy_limit` 接回给定的态，再用正倍数关系搬运同一联合重构。`Deficit` 对固定方向和任意四窗使用全混合矩收敛，保留每个分量的截断四点见证。
* `Classify` 在竞争原列上证明 $w(a_j)b(a_j)\to c>0$、倍数唯一和全混合矩收敛。`Reconstruction` 对每个分量词同时换元，借助 `RepresentsMoments.unique` 和 `joint_wick_unique`，得到任意重构在所有联合测试上的 $c^n$ 公式。

## 反射下界

[e82fd7d4](https://github.com/TheorySwampland/three-dimensional-o-n-model--lean/commit/e82fd7d46b9c309f88c5c128d99e79d46077544a) 在 [Endpoint](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Endpoint.lean) 补齐格点输入。采用[镜面折叠](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/ddcdecfaf71cca2b2dc1d7171638d3cada91c177/research/ising-to-o-n/work/sector/fold.md)和[反射下界](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/ddcdecfaf71cca2b2dc1d7171638d3cada91c177/research/ising-to-o-n/work/os/reflection.md)式 (7) 所需方向。

* 在有限图上对余半径和响应作同时线性检验。折叠角变量后，圆盘微分恒等式实现逐腿消去，空词由两份同荷系数的 Ginibre 比较控制。两个独立的同面参数用两次线性检验处理。
* 对部分半径的 Simon 不等式使用首次失效的递推。自由体积极限后，沿已有的远点平移比值列取极限，得到发散阈值的切割下界。
* 合并六面并逐层估计，推出每个 $q<3/2$ 都有任意晚的 $n$ 满足 $q n\le\log_2 X_{2^n}$。这里未声称 $X_R/R^{3/2}$ 无界，也未排除 $\Delta=3/4$。

## 原生核验

两条题面均已通过单文件严格增量编译。仅导入 `ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Result` 即可对冻结题面的两个完整类型分别应用原名证明项。原生 `statement` 复核首条指纹为 `2420ac718a1116bf`，第二条来源为 `ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Result`、指纹为 `dcdb3590611dc249`。两条均只依赖标准三公理，含私有导入的闭包无 `Challenge`，本批模块无未注册证明洞。未运行 Comparator。

## 后续批次

[90618b12](https://github.com/TheorySwampland/three-dimensional-o-n-model--lean/blob/90618b12/research/xy-cft/ENTRY.md) 已登记后续目标。下一批按 `dc36b749ea1d82faea51a668cc2bc03a4c791b17` 处理 `Collision.strict_dimension_and_collisions`，复场二点系数取一。随后按 `e93dd8278ab4c193a3861261213a2a5a84f57612` 处理 `FirstZero` 两条判据，各实分量二点系数取一。

## 复场单位与严格端点

后续三批取 [a38d08a6](https://github.com/TheorySwampland/three-dimensional-o-n-model--lean/blob/a38d08a6/research/xy-cft/ENTRY.md) 的次序和[输入](../input/README.md)。第二批冻结在 `dc36b749ea1d82faea51a668cc2bc03a4c791b17`。沿用 [85128b98 的严格端点](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/85128b98c0129445d27bc7ac69549bc22b41f781/research/ising-to-o-n/work/xy-cft/endpoint/strict.md)。以下覆盖均为原生 Lean 定理。

* [Collision/Unit.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Unit.lean) 的 `exists_unit` 在原题假设下给出同一个正单位、全律及全混合矩极限、非退化性、非高斯边缘和伸缩律，指数暂为 $1/2<\Delta\le3/4$。振动估计将移动格点的二点确定为连续场窄窗读数。欧氏运动和伸缩律使其正比于幂核，小格距可积上界排除接触项。用复场协方差系数的正平方根重新定标，得到 `UnitCovariance` 以及任意分离位置的 `GridLimit`。
* [Collision/Strict.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Strict.lean) 的 `Input.consequences` 已把严格指数、原格分片核局部平方收敛和全阶同号点裂归约到同一场的 `DoubleCollision`。这里只需每端两条同窗磁腿，两端收缩速度独立。`Higher` 用正系数和逐腿移除处理任意窗组。`Integral` 在严格指数下取 $2\Delta<p<3/2$，包括不同位置落在同一格胞的情形。
* `Fusion` 在假设等号 $\Delta=3/4$ 时，由普通二点正则变化和下节的 `prefixGrowth_of_power` 得到二荷倾斜纪录。用固定三盒、两列交换、按远点停留时间加权的开迹和反射 Cauchy 不等式，证明 [fusion.md](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/85128b98c0129445d27bc7ac69549bc22b41f781/research/ising-to-o-n/work/xy-cft/endpoint/fusion.md) 所需的两尺度下界。因此双碰撞消失即排除等号。此处没有引用第四批尚待证明的二荷幂降。
* 尚需证明 `DoubleCollision`。从 [Collision/Window.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Window.lean) 的定义及 `Collision/Strict.lean` 接续。当前条件归约及单位取法均已核对完整类型与三公理，含私有导入的闭包无 `Challenge`。此处尚未交付第二批的完整声明。

## 有限格点估计

第四批冻结在 `303f77d0765103047949a6f852407107f8819ab6`。[9f3d9d77](https://github.com/TheorySwampland/three-dimensional-o-n-model--lean/commit/9f3d9d77af67375e5bc06074e6ad1e245d6dab2c) 已在 [IntegerCharge/Growth](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Growth/) 证明有限折叠估计及增长归约。

* `Stop` 先将两套镜面参数的失效分为浅层与深层。浅层保留镜像差。深层按首次到访前的双荷递推估计重复到访，用标记点半径固定为一、其余半径继续衰减的比较函数控制总次数。再用横向反射和逐层求和。与临界轴值下界合并，得 `finite_stopping`。
* `Growth.secondAmplitude_eq`，把第二谐波振幅接到 `Qualification.amplitude`。`prefixGrowth_of_power` 只取同一临界自由态和二荷幂降。以 $\delta$ 和一的较小者为幂降指数，选 $l=\lceil R^{1-\delta/4}\rceil$，小半径另用平凡下界处理。`bubbleGrowth` 使用 $H_R^2\le27\,\mathcal B_R$，泡图在给定的 $R$ 求和。当时尚缺的无条件幂降已在[第四批交付](#第四批交付)补齐。未反向使用依赖增长纪录的 `drift/cone.md`。

## 两端点裂的同一系数

[Collision/Split.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Split.lean) 的 `Input.collisionLaw` 给出 [drift/collision.md (1)](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/85128b98c0129445d27bc7ac69549bc22b41f781/research/ising-to-o-n/work/xy-cft/drift/collision.md#L7-L32) 的任意光滑概率窗版本。所有 $k$ 和所有不同中心同时使用同一列系数 $b_k$，极限为 $b_kG(x,y)^k$。另有 $b_0=b_1=1$、$0\le b_{k+1}\le(k+1)b_k$，故证明 $b_2=0$ 即可完成本批。

* 整团平移直接使用格点的平面反射和沿良好路径的差分估计。同组允许重合，镜像范数只付异号配对。固定一个格点位移后沿其全部整数细分取场极限。
* 平滑时对重复窗用既有 `Decay.Graph.State.arm_le` 逐端比较。将固定窗对格胞的质量作有限平移平均，平均中至少一个平移的对应矩不超过上盖窗的矩。由平移模和两侧独立比较得到唯一极限，最后逐组极化。这样只需重复矩的比较，不用同时构造全部根前缀。
* [Collision/Defect.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Defect.lean) 传递了带号测试的半正定亏损和两次 Cauchy 上界。上述声明同 `Input.strict_of_double` 联合核查通过，公理仅标准三项，未导入题面声明。

## 严格亏损与极限表

* [Defect/Strict.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Defect/Strict.lean) 的 `Input.strict_collisionLaw` 将二荷系数的上界改进为 $b_2<2$。以单分量四阶截断见证给出复场亏损非零，用两次 Cauchy 及窗内正性将它传到任意两个非零正窗。此处尚未推出 $b_2=0$。
* [Mirror.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Mirror.lean) 在任意平移镜面上给出磁词有限实组合的半正定性及差向量的反射 Cauchy 界。[Stable](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Stable/) 给出有限个带符号源的右半平面判据，可对正负腿分别换单位，取逐项极限并对任意有限个非负实部的系数取齐次项。
* [Top](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Top/) 已证明[最高荷整除](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/85128b98c0129445d27bc7ac69549bc22b41f781/research/ising-to-o-n/work/xy-cft/kelvin/top.md)中从最高次配对恒定到零和方向三次及以上系数消失的代数推论、极化恒等式和指定配对误差界。此处的最高次和远端配对条件仍需在实际极限表上建立。上述定理均已联合核查标准三公理及无题面声明导入。

## 后续题面版本

按 [caa02457 的任务入口](https://github.com/TheorySwampland/three-dimensional-o-n-model--lean/blob/caa02457/research/xy-cft/ENTRY.md) 和[输入](../input/README.md)保留前四批次序。第五批取 `f7f5209a29900641709cecced7c4045ea35e466d` 的 `Planar.IntegerCharge.Exponent.charge_two_exponent`，指纹 `f8dcf6d2b0ab1a4b`。仅假设原题全弱极限，原格两式共享同一个指数，连续场两端的宽度独立。沿用已映射的定义路径。

## 复本与单环

* [Replica/Response.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Replica/Response.lean) 的 `Response.signed` 已实现 [7bef3252 删路估计](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/7bef3252/research/ising-to-o-n/work/xy-cft/endpoint/finite.md)和 [a83d08c2 一阶尾界](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/a83d08c2/research/ising-to-o-n/work/xy-cft/endpoint/perturb.md)所需的有限图比较。用圆盘微分递推先消去负色外腿，控制原有符号的单标与全正剂量下的二标近对、三标分离余项。二标保留扣除短边平方的 Gram 组合。另有折叠正性、实际两层图读数及其第一次竖步链上解。
* [Group/Pair.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Group/Pair.lean) 的 `Pair.bound` 按[保留真实配对](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/85128b98c0129445d27bc7ac69549bc22b41f781/research/ising-to-o-n/work/xy-cft/stress/ring.md)估计加一组标签前后的误差。主项保留原真空及恰一枚共同标记。误差的每一项至少抽取两枚不同标记，允许两枚落在同一点。已形式化整个标签组的翻转比较。
* [Replica/Series.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Replica/Series.lean) 的 `counted_two_mix` 可对任意两组带符号剂量逐项展开，保持第二层反号。翻转时的独立余组由 [Replica/Star.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Replica/Star.lean) 的三层有限图实现。`Star.mass_star` 给出三层真空比值的两层上界，`Star.chain_le` 允许两组竖边支撑交叠。仍需将带标记余项求和并控制各尺度，尚未得出多环转移。

## 单环求和与端点归约

* [Replica/Truncate.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Replica/Truncate.lean) 的 `Truncate.bound` 已完成一枚环的求和。两组剂量均可变号，新环的零次、一次项乘其实际真空。余项均在正图上计算且含两次标记。两次命中外腿时保留原重数，命中另一组竖边时保留对侧的余腿。用 [Replica/Ratio.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Replica/Ratio.lean) 的 `mass_add_le` 通过两次变参把正图真空比值控制在两组之间的二点平方和上，无同组平方和。
* [Stable/Cluster.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Stable/Cluster.lean) 使两种符号可用完全不同的标签映射。逐对二点有界即可沿同一超滤子取得所有词的聚点，保留半平面判据和指定边移除界。无需同一位置放入异号点源。
* [Terminal](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Terminal/) 给出两端矩阵的带误差极限与主方向、由折叠抽样比较得到有限正次数、由两符号小扰动和可积尾界推出双探针消失的条件推论。尚未在极限场上验证这些条件。以上与当前有限图定理合并核验，仅标准三公理，无 `Challenge`。

## 强融合版本

[708a87b7](https://github.com/TheorySwampland/three-dimensional-o-n-model--lean/blob/708a87b7/research/xy-cft/ENTRY.md) 追加第六批 `e1120feec9837953f75eba710233bc4132486449` 的 `Planar.IntegerCharge.Exponent.Fusion.charge_two_fusion`，指纹 `4e9001c508993db1`。按[强融合输入](../input/README.md#强融合)沿用第五批同一单位、场律和指数。连续场内各对位移独立，保留中心导数与同侧反射范数。前五批次序不变。

## 有限图余项与分离核

* [Replica/Screen.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Replica/Screen.lean) 的 `Chain.Schedule.normalized` 已给出单环归一化后随该环剂量平方衰减的余项。原图两种权重的行和分别控制两种电荷，单环内的短边只用加权行和。外部探针允许同一位置出现分属两层的异号腿。合并场与星图共享一个对称二点上界。[Shell/Row.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Replica/Shell/Row.lean) 用有序乘积把每一壳的分区行和转成严格压缩。
* [Replica/Probe/Pair.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Replica/Probe/Pair.lean) 的 `Frame.pair_le` 及 `Frame.triple_le` 分别给出正图二标及分离三标上界。二标中两个方向的双重直配逐项抵消，只留下至多一次原图短边，允许两标同点。[Replica/Reflect.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Replica/Reflect.lean) 将格点镜像正性传给两套独立配置上的联合连续局部观测，允许已带剂量的反射向量。
* [Spot/List.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Spot/List.lean) 与 [Spot/Collision.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Spot/Collision.lean) 对普通磁腿给出同一分离点核。沿倒数二进格距允许各格点任意移动至分离中心，极限等于独立收缩概率窗的读数。由空间位移的镜面上界得到连续性，再传递欧氏运动、齐次性、配对上界、消边和双团碰撞系数。未对格点二次谐波作收敛假定。以上与单环归一化联合检查通过，仅标准三公理，无题面声明导入。
* 待完成的关键步骤仍为多环转移、有限最高荷及两端互补比较在同一场上的应用。尤其同点异层重叠在格点读出，未使用临界二点的平方可积性。

## 响应与谐波版本

[d1ec84bd](https://github.com/TheorySwampland/three-dimensional-o-n-model--lean/blob/d1ec84bd/research/xy-cft/ENTRY.md) 保留前六批。第七批 `b295a9d989b539a407bf8c17b547d042d06eba3b` 的 `Planar.Response.strict_response_bounds`，指纹 `ec787de3bf850315`，只用第四批格点输入。第八批 `8ab1f0baae188695a3df5ea945b2b1e014802b05` 的 `Fusion.Harmonic.second_harmonic_limit`，指纹 `aabb785e142e6b80`，沿用第六批同一见证。三半端点下分离位置与涂抹分别用轴向单位和盒单位。

## 全格上的逐环替换

* [Replica/Free](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Replica/Free/) 以两个独立的原题自由态为底，传递任意有限支撑的实剂量、折叠正性、归一化截断和一阶响应。有限图的扣除边用该有限图的真实读数，随体积一起趋向自由态的二点，未在有限体积使用平移不变性。镜面测试允许同侧带整块剂量，并保留镜像后真空相等。
* [Replica/Layer.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Replica/Layer.lean) 的 `Ordered.step` 对任意有限有序壳族、任意子族及尚未选入的一壳给出[逐环剂量截断](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/1149433b/research/ising-to-o-n/work/xy-cft/endpoint/sample.md)。每壳各除自身真空。若壳的费用分别为 $m_j$，总费用不超过 $T$，每个方向的外腿数不超过 $d$，单次余项至多为 $C(d,T)m_j^2$ 乘外腿权重积。常数不依赖壳数。该估计保留其余壳的指数，尚需结合场内降阶并取各极限。正图的单标、二标、三标估计也已在同一归一化下得到。
* 联合核验覆盖逐环余项、正图探针、带号尾界、反射 Cauchy 及无剂量双复本分解，公理仅标准三项，不含 `Challenge`。本节尚未给出端点转移的极限公式。

## 壳层选取

[Ring](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Ring/) 在二进细网格取平移立方盒的均匀平均。壳层另乘相对中心的二点幂核倒数，保证每个样本的短边单位相同。[行和](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Ring/Row.lean)对任意中心都有界，近对另保留三维体积因子。固定有限组分离壳层后，`exists_capacity` 和 `Plan.ordered` 在充分细格距上验证逐环截断所需的内部条件。仍须结合外腿、反射降阶及极限次序。上述结论联合核查仅标准三公理，无题面声明导入。

## 共形与有限图版本

[e011d2db](https://github.com/TheorySwampland/three-dimensional-o-n-model--lean/blob/e011d2db/research/xy-cft/ENTRY.md) 保留前八批。第九批 `217912dd2f8457bdb6c69d2b89a09a43244dcf6c` 的 `Planar.Stress.conformal_stress_of_four_point`，指纹 `9b43f9a4499073bc`，按每个实分量取单位二点。第十批 `632b2c0ef71ce4bf0558a5f3394cf7a5054312e3` 的 `SignedSource.max_response_eq_cut` 与 `Growth.box_growth_at_every_radius` 分开验收。前者的 $q$ 改变半径平方，$r$ 只缩放外腿。后者使用第四批全方向荷界，要求每个指定半径均成立。第四批前缀最大值命题保持原样。

## 外腿与降阶系数

* [Ring/Front](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Ring/Front/) 提供磁场单位下的逐环替换、任意子族的统一上界以及正图的一至三标估计。远负腿逐腿保留各自的半径因子。二标中扣除的边仍为原格二点，整个估计一起换单位。
* [Descent](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Descent/) 完成[三条边的实根论证](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/85128b98c0129445d27bc7ac69549bc22b41f781/research/ising-to-o-n/work/xy-cft/kelvin/descent.md)。从有界次数表的半平面不等式逐个加入四个指数源，确定支撑及导数，保留重根、零多项式和特化降次。短边二阶取等时得到等重根，再用平移倒序后的根平方和界证明逐列刚性。`Model.factor` 给出全部系数，`Model.square` 给出预言降阶余量的反射平方为零。这里仍须对实际平均极限表建立有限最高荷、二阶取等和中性分解。
* 上述条件推论已联合核验，仅用标准三公理，无题面声明导入。

## 反射与中性组

* [Ring/Mirror.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Ring/Mirror.lean) 的 `Paired.cauchy` 保留外侧全部有号指数。场及其镜像在同一尺度合并计费，逐对真空由两组之间的二点比较控制。所得外侧范数界在固定几何下与细格距及内侧有限线性组合无关。
* [Group/Word.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Group/Word.lean) 将中性组的正向、翻转比较从图上传到全格及场内任意非负紧支窗。两方向的误差分开，重合标签保留重数。
* [Terminal/Draw.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Terminal/Draw.lean) 给出两层全部分配与同层、异层二项计数的恒等式。[Top/Mark.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Top/Mark.lean) 与 [Top/Opposite.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Top/Opposite.lean) 控制双重叠反向项中的指定边误差与首项。上述定理联合核验通过，仅标准三公理，无题面声明导入。实际读数的多环极限和两端正性仍待接入。

## 径向谱版本

[92ee268f](https://github.com/TheorySwampland/three-dimensional-o-n-model--lean/blob/92ee268f/research/xy-cft/ENTRY.md) 在前十批后追加 `fb324277147d41b99a6683ec177ed509e777db99` 的 `IntegerCharge.Radial.charge_convexity_and_gap`。已给共形子列，采用复二点单位，按 $e^{-D}$ 的变分能量计重数。

## 格点窗与碰撞控制

[Cloud](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Cloud/) 直接对全格有限支撑的非负窗给出两种标签独立的稳定表。每次出现独立抽样，按同一磁单位还原格点词。[Local.read](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Cloud/Local/Read.lean) 对异号分离的紧集把分离点估计传到格点读数，允许同号窗重叠。仅要求各对独立抽样的近邻概率一致趋小，因而能在连续窗外保留已经互离的单点探针。[内侧线性组合](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Cloud/Linear/) 给出归一化反射 Cauchy、双层张量积和同一站点的两种竖边插入。联合核验仅标准三公理，无题面声明导入。

## 点裂读数与最高荷

* [Point/Joint.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Point/Joint.lean) 在先固定点裂宽度、再细化网格的迭代滤子上取共同聚点。所有正负位置分离的词共用一张表。普通互异位置和两个同号团的值由极限唯一确定。一般混合重合位置尚未断言与取法无关。
* [Point/Cap.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Point/Cap.lean) 把 $b_k=0$ 传到由任一坐标平面隔开的 $k$ 枚同号点裂。允许外侧有任意有限个同号团，且每一团可有重复标签。[Point/Far.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Point/Far.lean) 给出远端纯荷与有界正位置之间的一致估计，在空间缩放后应用同一个碰撞系数。
* [Descent/Surface](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Descent/Surface/) 对短窗和点源同时保留原向与翻转矩表。格点的两次比较在共同聚点中只需两条消失边即给中性分解。有限最高荷和单侧二阶系数的取等尚需证明。联合检查通过，仅标准三公理，无题面声明导入。

## 独立补充题

[154959b8](https://github.com/TheorySwampland/three-dimensional-o-n-model--lean/blob/154959b8/research/xy-cft/ENTRY.md) 追加 `2c8560efbf4f1990a26badee48603f61baf19811` 的 `Growth.pointwise_two_point_lower_bound`，指纹 `d81e259fc09dc3b6`，取逐点 $-3/2+δ$ 的严格版。角流为 `3035f6f2078027d36f8d0bda87d5351c4cc5c155` 的 `Current.current_lower_bound_of_full_limit`，保留法向负号、切向正号。两项均在原十一批之后。

## 保留外侧指数的分组

[Gate](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Replica/Gate.lean) 从原图的整组翻转出发，标记内侧负腿与外腿或竖边的连接。连接落在竖边时在另一层留下一条腿。先求和再取自由极限，允许剩余剂量变号。[Ring/Passage.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Ring/Passage.lean) 的 `Plan.neutral` 保留中性组的实际原格读数，`Plan.excess` 处理内侧负荷较多的分配。每次跨组都把一条腿的内侧单位换成外侧单位，其余远腿不丢失距离因子。联合核验仅标准三公理，无题面声明导入。接下来用这些估计在两种复本分配之间传递单腿。

## 奇词投影

* [Odd/Project.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Odd/Project.lean) 完成[奇词多环](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/85128b98c0129445d27bc7ac69549bc22b41f781/research/ising-to-o-n/work/xy-cft/stress/odd.md)在两正一负内团上的有界外腿版本。外侧为指定层数以内的全折叠词，可用概率窗，保留每一枚远端负腿的幂律单位。若空壳时单腿在一个小邻域的读数接近 $L$，内团读数由 $L$ 乘共同系数逼近。误差对所有满足几何及单腿条件的外词一致。共同系数保留原格四点，至此未先设远腿极限。
* 递推从外至内安放负剂量壳。每次保留旧壳全部指数，用中性组与多余负腿估计转为单腿。两种折叠正性同时控制最后的三腿项。固定总剂量后细分步长，使累计误差任意小。[Blend](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Odd/Blend/) 连接空壳的两复本分配与同一张点裂表，单腿近似在坐标平面隔开的固定外词上成立。联合检查仅三项标准公理，无题面声明导入。尚需比较各外词、建立严格亏损、完成带两枚同号腿的转移。

## 单腿亏损与远端读数

[Gap.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Gap.lean) 用四点的严格亏损和一枚负剂量壳，得到归一化单腿系数的统一界 $0\le a\le A<2$。远腿满足单位条件，近腿满足 $0<\|v\|\le1/16$。此处不使用局部平方可积性。

[Pole](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Pole/) 把奇词投影用于固定远腿、分离的三腿外词和趋远的纯荷。若已有有限最高荷 $d\ge2$，[highest](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Pole/Highest.lean) 证明朝内半空间的单腿极限为 $2(1-1/d)$。先取远端极限，再收缩近腿。联合核验仅三项标准公理，未导入题面声明。有限最高荷的存在以及排除 $d\ge2$ 仍待证明。

## 后续角流与荷谱

[8a64a0e6](https://github.com/TheorySwampland/three-dimensional-o-n-model--lean/blob/8a64a0e6/research/xy-cft/ENTRY.md) 在原两项补充题后依次接下列题面。第九批共用定义移至 `Planar/Definition/Four.lean`，原声明指纹不变。

* `47f887a9898f64212292826c9b78b7dcb6005e8d` 的 `Current.current_lower_density`，指纹 `6d87fb8defe1cadb`。二进前缀下密度严格超过 $3/4$，升级至全距离时才用半盒比条件。
* [24975803](https://github.com/TheorySwampland/three-dimensional-o-n-model--lean/blob/24975803/research/xy-cft/ENTRY.md) 将荷谱底题更新为 `928c825c5743904fbcef77d487fe02e1c25b03d7` 的 `IntegerCharge.Radial.charge_ground_law`，指纹 `3b866c178855b07b`。一般情形为谱底投影秩上界。荷二谱隙的三项充分条件取析取，分别为 $B>0$、非零全格距弱极限、非高斯且前三荷取到谱底并有两个非零相邻磁跃迁。保留格点 $D_2=3/2$ 的可能。
* 同一 `47f887a9` 的 `Current.spectral_edge_of_bounded_twist` 与 `Current.current_bounds_of_bounded_twist`，指纹分别为 `44cd0c28b2219bdc`、`4adc033eab704298`。两项均以标准柱界为前提。

## 可分离的同号团

[Point/Isolate.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Point/Isolate.lean) 通过反射平方差控制一团点裂在任意外侧分裂上的振幅，可逐团消去取法依赖。[Point/Slab.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Point/Slab.lean) 由此处理两端同号团和带内任意互异标签。允许两端各自有任意重数。

[Pole/Moving](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Pole/Moving/) 把单腿和三腿投影推广到近腿与外腿同时移动的乘积滤子。近腿位于原点穿孔邻域，三腿外词的移动点取在两端之间。联合原生检查仅标准三公理，未导入题面声明。

## 短窗强降荷

[Lower.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Lower.lean) 建立任意固定正时刻反射面的单层平方差极限。采用趋零的二进半径和原格均匀方窗，逐点除以复二点核。二进选择使反射中心在充分细的网格上精确对齐，未限制原问题的格距。

* 先在固定半径下细化网格并点裂，再取内外半径的迭代极限。[Comparison](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Lower/Comparison.lean) 对固定外环的整个紧支撑一致比较。有限半径平均的非对角项共用一个短腿系数，余下对角项由反射两表的配对界控制。
* 无最高荷假设时，一荷、二荷的强降荷系数分别为 $1$ 与 $a$，其中 $0\le a<2$。给定有限最高荷 $d\ge2$ 后，$a=2(1-1/d)$。此时[同号次数上限](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Lower/Cap.lean)对每个固定有限窗成立。取正反两表共同聚点，得 $i\le d$ 时强降荷系数 $i(d+1-i)/d$。
* 全部受影响文件按导入顺序原生增量构建通过，联合检查仅标准三公理，未导入题面声明。下一步在两复本共用同一竖边的格点读数上实现转移，以证明最高荷存在。

## 竖边转移

[Vertical.move](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Vertical.lean) 保留两层共用同一站点的竖边插入。把其中的正腿换成端点处的独立点裂后，反射平方差分为同号碰撞误差和归一化负腿的有界读数。误差对具有同一反射上界的全部带号外词一致。两个端点通过单位板中面在原格上精确反射，同一组半径可同时用于两端。

[Vertical.cap](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Vertical/Cap.lean) 将单层碰撞系数的零值传给任一端的双层分配。以上联合检查通过，仅三项标准公理，无题面声明导入。尚需带实际剂量的逐环迭代及最高荷排除。

## 有限最高荷

[Evolution.euler](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Evolution.lean) 对实际带号壳叠逐枚插入，保留每个壳自己的真空因子。每步对有限个候选半径取平均，同一批壳可作用于全部满足间隔和长度限制的外词。固定总剂量时，累积误差随步数趋于无穷而消失。右端的互补矩阵只在有限最高荷成立后使用。

[Degree.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Degree.lean) 先在左端用正负两向总剂量，将折叠正性化为同层和异层抽样的比较。再使外侧两组点分别趋于原点和单位时间点，保留所有分配的二项重数。由 $a=2s^2$ 和 $0\le s<1$ 得到 [有限最高荷判据](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/85128b98c0129445d27bc7ac69549bc22b41f781/research/ising-to-o-n/work/xy-cft/endpoint/degree.md)。`Input.finite_degree` 证明存在正整数 $d$，$k\le d$ 时 $b_k>0$，$k>d$ 时 $b_k=0$。

联合原生检查通过，只有标准三公理，不含题面声明。还需在 $d\ge2$ 下完成两端互补转移、宏观小剂量的响应控制和远端正奇项矛盾。严格端点题尚未完成。

## 互补转移和严格正项

* [Coupled.joint](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Coupled.lean) 在每次取平均时同时保留有号读数及其全正比较。两种剂量共用同一批真实壳，真空因子相同。两端先后转移，后一步可依赖前一步选到的壳。已将单端递推写作双符号递推的特例。外部带宽与已有壳半径可以独立，保留负腿和各壳的实际间隔。
* [Peak.Strong.lower](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Peak.lean) 在假设 $d\ge2$ 下证明，存在两个固定互离闭窗，远端充分远后，每对窗内点的反向项减去同向项都至少为一。用三标签最高荷表的整除关系和消边界给出严格正项，移动标记也成立。此项无积分或局部平方前提。
* 受影响的模块及 `Input.finite_degree` 重新构建通过。联合检查仍为标准三公理，未导入题面声明。还需将带宏观剂量的折叠正性和开迹响应估计接入两端转移，将严格正项同远端消失结论相抵。

## 接续的补充题

[52b547de](https://github.com/TheorySwampland/three-dimensional-o-n-model--lean/blob/52b547de/research/xy-cft/ENTRY.md) 的补充题 4 至 7 沿原顺序登记。

* `686ba151` 的 `IntegerCharge.Exponent.charge_two_susceptibility`，指纹 `d8f258bad89a5930`。二荷盒和为含原点的 $\sum K$。
* `aa4d7635` 的 `IntegerCharge.Radial.strict_charge_convexity`，指纹 `3d6f385057e5bcbb`。同一共形子列和 $B>0$，分别接入内部流系数为正和为零的分支。
* `aa4d7635` 的 `Current.spin_one_of_bounded_twist`，指纹 `da3ce63cf96f7c95`。使用实分量单位、四点输入和标准柱界。
* `a6d55ac6` 的 `Current.current_band_of_spin_growth`，指纹 `daf8f1b9cc312ace`。常数与起始半径在选择逆温之前确定。

## 严格端点交付

[Collision/Result.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Result.lean) 完成 `strict_dimension_and_collisions` 的全部结论。冻结题面为 `constructive-qft--comparator@dc36b749ea1d82faea51a668cc2bc03a4c791b17`。假设为同一自由磁化率阈值下全格自由态、原格场和某一正单位中的非零全弱极限。保留复场二点系数一，同一正单位同时给出 $1/2<\Delta<3/4$、原格二点的局部平方收敛、连续场两组同号点裂的所有高阶消失。

* [Projection](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Projection/) 保留两端幂次的完整二项展开，先固定实际剂量，再消去超过最高荷的分配。两种符号和两端的极限共享一张有限壳抽样表。
* [Probe/Response.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Probe/Response.lean) 先选外截断和响应参数，再定总剂量和远距，最后才能选内截断。近对角用扣除两条直边后的单边开迹上界，分离区域用转移后只有一枚宏观窗的估计。全程不预设局部平方收敛。
* [Signal.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Signal.lean) 在同一迭代极限上证明空读数抵消，从而双探针读数趋零。若最高荷至少为二，这与两个互离窗上的一致正下界矛盾。故最高荷等于一。[Strict.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Strict.lean) 用融合和纪录排除 $\Delta=3/4$，再得原格局部平方收敛和任意收缩窗结论。保留首批两条原证明，未引入反演或额外母尺度条件。

冻结题面完整类型的原生 `example`、实际声明、公理依赖与导入闭包检查均通过。指纹 `5b29b867e7b4d088`，来源 `ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Result`，无未注册证明洞。含私有导入的工程闭包为 4773 项，不含 `Challenge`，公理仅 `propext`、`Classical.choice`、`Quot.sound`。未运行 Comparator。下一项为 `e93dd8278ab4c193a3861261213a2a5a84f57612` 的 `FirstZero.full_limit_iff_local_convergence`。

## 局部首零点判据

严格端点原型已由题面端验收并登记于 `faf42723`。第三批按 [e93dd827](https://github.com/ACACIA0047/constructive-qft--comparator/blob/e93dd8278ab4c193a3861261213a2a5a84f57612/QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Challenge.lean) 固定，原名 `full_limit_iff_local_convergence`、`conformal_limit_iff_inversion_test`。只映射定义和共用的换单位分类，第二条保留每个实分量单位二点、球内同一主窗、差的正部和独立趋零的两个格距。

* [Limit.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Limit.lean) 已证第一条正向 `local_of_full`，适用于任意非零实探针。原格任意正格距及任意聚点的带号矩表保留半平面正性，有限乘积趋于指数积分。闭球上用阶乘界控制极限，零点只在虚轴上。首参数收敛覆盖极限整函数无根与重根两种情形。`local_iff_common` 把原格条件等价地写为全部聚点在许可增量上首参数相同。
* [Positive.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Positive.lean) 在任意主窗两槽加同一枚小窗。已知非高斯子列给出严格二阶系数亏损，无根的整函数只能是平方幅度的一次指数，故有严格正的共同首参数。主窗全零也适用。
* [Variation.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Variation.lean) 在开域内保留正余量并精确换格距。仅由局部首根收敛，已证探针单位的全格距幂比和 $1/2<\Delta\le3/4$，未假设任一聚点的高阶矩满足伸缩律。上述结论原生增量构建及三公理检查通过。逆向还需热核探针定二点、共同首参数恢复完整场律。第二条待接球内反演。

后续依 [9f95f180](https://github.com/TheorySwampland/three-dimensional-o-n-model--lean/blob/9f95f180/research/xy-cft/ENTRY.md) 保持原序。二荷盒和优先证 `48ed67f3` 的 $\exp(c\sqrt{\log T})$ 强式。原补充题之后接 `e321c906` 的 `Inversion.conformal_limit_iff_response`、`conformal_subsequence_of_reversal`、`conformal_limit_iff_reversal`。两层正耦合、连续二进前缀和全倍增表各自独立，整表相对熵只用作充分条件。

## 共同纯幂二点

[Heat.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Heat.lean) 已由 `LocalConvergence` 推出 `grid_of_local`。沿每一列收敛的磁矩以原格振荡界取得分离二点读数，由可积上界同时识别全部涂抹二点。旋转和平移用各自的重构。高斯探针经配方后给径向核的全部热核读数，以多项式一致逼近证明分离核唯一。再对原格换元，即得全格距幂核和同一常数定标。`covariance_of_mesh` 给这一单位所有聚点的复二点系数一，包含对角控制。三项核心结论及其公理已通过原生检查。

仍需从首参数共同恢复高阶磁矩。与探索端对过的可用简化是同号平方点裂消失时，单槽点窗生成函数对增量仿射。可在局部重数极小的主窗上比较零图。这里尚未把第二批以 `HasFullLimit` 为前提的点裂结论用于任何未证全极限的场。

## 单槽点窗和双向返回

采用 [637f06af 的单槽仿射证明](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/637f06af/research/ising-to-o-n/work/xy-cft/affine.md)，只要求一份参考场具有单侧平方零值。

* [Branch](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Branch/) 在复参数双盘上以压缩映射解出单槽增量。先在每个固定窗允许的正区间上得到共同零点，再用恒等定理继续，未假设增量区间对缩窗宽度一致。[Local.simple_minimum](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Local/Simple.lean) 在单侧零值假设下证明，局部极小重数为一，且可在开域内选到集中在同一点、一次响应不退化的一列窗。
* [Pencil.Tracks.identity](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Pencil/Identity.lean) 只对第一份场使用仿射极限。在零径向振幅处继续所得的方程以同一协方差使第二份场达到迹界，交错级数和抽腿递推消去所有二次及以上的缩窗项。于是两份场的一次响应在原点附近有相同的对数导数读数。
* [Orbit.recurrent](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Orbit/Return.lean) 对共同单位的二进格距取双向返回样本。先用 Hermite 坐标上的概率律识别超滤极限，再于极小闭不变集对可数项读数取共同相对连续点。任意固定磁矩及单位距离所有阶的点裂系数沿同一对滤子返回。正首参数排除了高斯，原来的非高斯定理给出全部四窗严格性。[Orbit.Gap](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Orbit/Gap.lean) 在任意一对互离点的邻域选得严格四阶亏损。
* [Side.lean](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Side.lean) 已在样本上从双端同号平方消失推出单侧消失。用两枚辅助窗和垂直反射面接合两半空间，由亏损半正定性处理跨两侧的负腿，再用势核的一致小量估计去掉薄层。无需测试之间分离。

上列原生检查通过，核心定理仅标准三公理。仍须在选定的双向返回样本上证明双端平方消失，接上单槽对数导数识别局部全部磁矩，并用共同尺度比取回整个场律。未把复返律当作伸缩协变律，未交付第三批题面。

## 双向返回样本上的降阶

[Orbit.selected](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Orbit/Choose.lean) 已把读数返回推广到同一份样本上每个阶数、每对不同的实际位置，并在相对邻域内一致控制分离构形。固定宽度先沿所选二进尾取格距极限，随后才令宽度趋零。单位距离读数为零时，由反射中点不等式迭代传给全部距离。正的读数仅作刚体换元。

* [Gap.strict](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Orbit/Gap/Strict.lean) 在单位轴端附近选一个严格亏损的位移。沿向内返回，在壳内一块固定相对大小的子立方保持严格亏损。其余位置只需非严格边界。两块分开估计后得到 $0\le a<2$。
* [Layers.highest](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Orbit/Layers.lean) 沿另一个向外返回构造远端列。若有最高荷 $d\ge2$，则 $a=2(1-1/d)$。原点的前三项降阶无需预设最高荷。
* [Lift.move](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Orbit/Lift.lean) 对同一族有限壳给出两端转移。分裂误差中使用镜面决定的实际距离，同一距离三项相消。已核对上述接口与隔面消失，公理仅标准三项。还须接 Euler 比较得到有限最高荷、排除 $d\ge2$，再接局部场律识别。

[5aacb14d](https://github.com/TheorySwampland/three-dimensional-o-n-model--lean/blob/5aacb14d/research/xy-cft/ENTRY.md) 增列的固定格步应力排在原格反演检验后。题面 `d866bd00` 的 `Planar.Stress.Fixed.fixed_lattice_stress` 指纹 `0dc5a20061034050`，`Planar.Definition.BondCurrent` 和 `Twist` 各映射一次。

## 复返样本的单侧平方

[Orbit.Selected.finite_degree](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Orbit/Folded.lean) 由同步带号与绝对剂量的 Euler 比较得到单位距离的有限最高荷。两种投放方式共用同一批抽样半径，有限次数只读其中带号分量。[Orbit.Selected.square_zero](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Orbit/Output.lean) 把两处标记窗的均匀正下界和小剂量衰减放到同一向外返回，排除最高荷至少二。因而双端同号平方消失，再由反射接合得单侧平方消失。以上结论只需要选定的复返样本。主定理与双端 Euler 转移均已原生构建并核对三公理。

下一步从首参数相同恢复局部各阶矩，先在局部最低重数处用单槽仿射，再对增量取最高次。第一条逆向及球内反演判据尚未完成。

后续按 [c67ad396](https://github.com/TheorySwampland/three-dimensional-o-n-model--lean/blob/c67ad396/research/xy-cft/input/README.md) 在固定格步应力后追加 `b2b0a385` 的 `Scaling.Inversion.Absolute` 三项。相图端 [3b0b569d](https://github.com/TheorySwampland/three-dimensional-o-n-model--lean/blob/3b0b569d/ONModel3D/StatisticalMechanics/Susceptibility/Moment/Planar.lean) 的 `Susceptibility.Moment.lower` 已给每个 $1<A<3/2$ 的全半径下界，另有 `Bond.split` 和 `Bond.dominate` 可用于后续增长题。严格超过三半次幂仍需单独证明。

## 局部首零点等价交付

[FirstZero.Result](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Result.lean) 已按 `e93dd827` 的完整声明证明 `full_limit_iff_local_convergence`。在原窗上预留严格正余量，选极小重数后平移主窗及其标记，得到一块对所有聚点共用的开集。两列同点缩窗取均值可以消去第二列的一次响应非零条件。对双槽增量，在 $2n+2$ 个固定正节点用 Lagrange 插值恢复 $2n+1$ 次项。逐阶识别局部磁矩后，对每个紧支测试分别换网格并平移，任意两份聚点的全部磁矩相同。由紧支向量窗的指数可积性和特征泛函唯一性得到场律相同。

原生严格构建、冻结类型 `example`、原生声明和公理检查通过。指纹 `a7f41ee0e8bd73fc`，无未注册证明洞。含私有导入的 5041 项工程闭包完整，含本项 320 个模块，无 `Challenge`，仅 `propext`、`Classical.choice`、`Quot.sound`。未运行 Comparator。证明没有判定原格首参数是否实际收敛。第三批下一项为同题面 `conformal_limit_iff_inversion_test`，保留独立格距的单侧条件。

## 球内反演判据交付

局部首零点等价式已于 `475d4988` 登记验收。[FirstZero.Inversion](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Inversion.lean) 按 `e93dd827` 证明同批第二条 `conformal_limit_iff_inversion_test`。

* [Ball.Test](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Ball/Test.lean) 对原比较取两列独立格距。缩小一次增量邻域后，反演变换后的增量仍在原邻域，交换两列再比较就得到首参数相等。用第一条得到全格距极限，再在复二点单位中以正首参数和小伸缩识别候选维数。
* [Ball.Selected](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Ball/Selected.lean) 以全极限作每个二进尾的共同场律，恢复同一开集上的全部实分量混合矩。用 $\sqrt 2$ 将复二点单位换成每个实分量的二点单位。[Kernel.Transport](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Kernel/Transport.lean) 用概率窗把局部比较变为分离核等式，再在互异、远离极点的构形上解析延拓。零阶包括在内。
* 从共形性回推测试时，[Contact](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Contact.lean) 按支撑相交的槽对数作归纳。固定一槽的集中点，再从另一槽裁去薄层。其协方差对所有单位质量的第一槽一致趋零。逐行配对界和反演下的二点恒等式使两边余项都消失，因此原窗允许相交和重复。

原生严格构建、冻结类型与证明项核验通过。指纹 `05b644601afc2c07`，含私有导入的 5082 个工程模块齐全，其中本项 359 个模块，无 `Challenge` 和未注册证明洞，仅 `propext`、`Classical.choice`、`Quot.sound`。未运行 Comparator。此处没有证明原格反演测试实际成立。下一项接第四批 `Growth.charge_two_power_bound`。

后续以 [767fd645](https://github.com/TheorySwampland/three-dimensional-o-n-model--lean/blob/767fd645/research/xy-cft/ENTRY.md) 为准。第八批先取 [5c383cf3](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/5c383cf3/research/ising-to-o-n/work/xy-cft/endpoint/coincidence.md) 的全极限二荷严格上界，解决 `Strict.local_square_of_full_limit` 后复用。局域绝对磁化后的全整数荷、真实角流及单盒固定格步应力共用 `Planar.Definition.Recovery`，不加正剪切假设。

题面端 `303b0f03` 已核验第三批第二条。题面 `c66d0ec3601611f0` 和解答 `05b644601afc2c07` 的指纹差异来自 `changedLaw` 分文件后重新生成的两个辅助证明，Lean 内核已确认定义等价，保留当前装配。

## 二荷历史与短段

* [History.Ratio](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Growth/History/Ratio.lean) 用无限臂三角式和两个最大点证明[任意过去尺度的单向比较](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/65249a60/research/ising-to-o-n/work/xy-cft/drift/ratio.md)。以 $L_j$ 表示两个平滑单位之比的二进对数在过去的最大值。提高平滑指数使 $L_j$ 不减，因此任一固定指数下的线性增长就给出全部整数半径的二荷幂降。超一次普通纪录满足[二荷正规性](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/38567c96/research/ising-to-o-n/work/xy-cft/winding/record.md)，不需要四阶消失。
* [History.Slow](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Growth/History/Slow.lean) 若 $L_j-L_i\le\tau(j-i)$ 对全部 $i\le j$ 成立，在普通斜率 $5/6$ 的纪录也可以控制二荷的完整历史。违反该条件的指标数乘 $\tau$ 至多为这一前缀的总增量。
* [Slice](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Growth/Slice.lean) 复用短段试验。在两种定向的四腿上先用双复本乘积下界和求和 Cauchy 不等式，再以环内消去估计换回同点读数。短段界只需这一处的慢增条件及实际纪录，去掉全格的四阶消失前提。以上模块原生构建与公理核验通过。

尚缺长段在局部四阶消失下的估计、非纯幂复返表与二荷下界的矛盾。下一步将已有长段证明中的全局条件限于给定的尺度列，保留原定理并核验受影响模块。与相图端、题面端已协调。后续真二荷盒和另见 [a5f5e4ca](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/a5f5e4ca/research/ising-to-o-n/work/xy-cft/endpoint/power.md)，仍按原顺序处理。

## 二荷幂降失败时的纪录

[Length.rich](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Growth/Length/Result.lean) 已把第四批第一条的反设归约为一族指标。对某个固定正 $η<1/8$，这族指标有正上密度，每个都是斜率 $1+η$ 的普通纪录。固定放大盒的四阶亏损有统一严格正下界。平滑指数 $3-η/2$ 下，全部过去的平均代价最终小于任意指定正数。这里只取正上密度，未宣称这族指标具有正下密度。

* [Long.Profile.Scope](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Long/Profile/Scope.lean) 将长段输入限制在指定列。固定偏移与盒大小后才取该列的极限。原本从全局四阶消失推出的长段结论仍保留。
* [Length.Expense](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Growth/Length/Expense.lean) 删除慢增条件或指定列失效的端点，再对同一次有限盒试验比较长短段和首穿越。端点总开销仍小于线性余量。若每一放大盒的固定正亏损都稀少，这一比较给出矛盾。
* 原生共锁逐文件检查已通过改动的长段模块、非高斯性结论和相图侧受影响的下游。新归约和旧非高斯性定理均只依赖三条标准公理。原格二荷幂降尚待把复返样本的同号二次正下界与降阶矛盾合并。

[aa95ef4c](https://github.com/TheorySwampland/three-dimensional-o-n-model--lean/blob/aa95ef4c/research/xy-cft/input/README.md) 追加补充组。按原顺序，题面 `ecd02297` 的 `charge_two_power_growth` 接真二荷盒和与同一批半径的四阶亏损。之后 `878e5ff4` 的 `exists_joint_harmonic_limit` 用 [63e07fb4](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/63e07fb4/research/ising-to-o-n/work/xy-cft/companion.md) 的一、二荷共同四分量极限及重构。只取一列，不要求全格距弱极限。

## 复返样本上的二荷正性

* [Return.selection](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Growth/Return/Selection.lean) 从长段纪录的正上密度选取任意长的有限块。对块平均取不变概率，在纪录集正质量的部分作双向复返。可数多项可测读数在同一对返回滤子上回到原值。
* [Sample.Family.recurrent](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Growth/Sample/Result.lean) 同时返回场律和所有整数荷的分离读数，归一化使单位距离复二点等于一。收缩和放大都使用该样本自己的径向二点函数。四阶严格亏损来自原先选定的放大盒。
* [Sample.positive](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Growth/Sample/Window.lean) 把成对返回的内端再退两个二进步，利用慢增历史与双尺度估计，先在原格固定有限间隔取极限，再收缩两窗，得到同一场的单位距离二荷读数严格为正。
* 两尺度估计允许普通历史斜率在一与二之间。独立固定尾部所需的分离界和原齐次定理已分别核对，原生构建和三公理检查通过。尚须证明上述非高斯双向复返场的二荷读数消失。未假定该场是全极限或有纯幂协方差。

## 壳层与远端归一

[Price.exists_selected](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Growth/Price/Result.lean) 已在二荷幂降的反设下构造 [SelectedAt](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Orbit/General.lean) 和严格正的二荷读数。只需证明该结构的二荷读数消失。

* 设 $g(r)$ 为真实径向二点读数，估计用 $f(r)=r^{-2}\sup_{0\le t\le r}t^2 g(t)$。超一次纪录给出原点处 $t^2g(t)\to0$。单调性和四分之一尺度界控制固定收缩的代价，包络接触点给出任意小的可用壳层。原格估计沿同一尾部成立。
* [Odd.project_at](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Odd/Project.lean) 的逐层误差使用 $f$，实际抵消保留 $g$。固定倍率的比较只在双向返回上使用。沿外向返回，$g(R)/f(R/2)$ 有严格正的统一下界。
* [Leg.remote_compare_at](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Orbit/Leg/Remote.lean) 在三角式两侧先约去这一比值的同次幂。[Leg.highest_at](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Orbit/Leg/Highest.lean) 沿内探针满足有限比较常数的正半空间滤子给出最高荷系数。齐次核保留原接口。以上新旧定理均通过原生构建和三公理核验。

## 非齐次返回的短窗降阶

* [Gap.strict_at](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Orbit/Gap/Strict.lean) 在单位距离附近选取四阶有严格亏损的点。对同一小返回先以一荷与二荷读数共同控制其邻域，再固定相对宽度、价格常数、壳容量和小剂量。远腿的估计保留 $f(1)$。在短窗中保留固定正比例的亏损，从而斜率严格小于二。
* [Layers.highest_at](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Orbit/Layers.lean) 对假定存在的最高荷 $d\ge2$ 得到平均降阶系数 $i(d+1-i)/d$。一般情形先得到零、一、二荷的三个系数。内外窗取有序极限，有限半径族中的对角项由反射表控制。仅在网格足够细、站点处于短窗区域后使用权重非负性，不对 $g(0)$ 作约定。
* [Lift.move_at](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Orbit/Lift.lean) 将同一组平均降阶式传给任一端的有界外部泛函。相关新旧证明均经原生检查与三公理核验。尚待有限次数、双端转移及小剂量消去最高荷。

## 复返样本的有限次数

[SelectedAt.finite_degree](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Orbit/Folded.lean) 已给出无纯幂假设的有限次数。若二荷幂降失败，前面同一个样本的二荷读数为正，故其最高荷至少为二。

* [Flow.capacity_at](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Orbit/Flow/Budget.lean) 沿内向返回先固定壳层常数与容量，再细分正负剂量。新环只需从该返回中选取。外部泛函的反射界和单步误差沿同一网格尾部使用。
* [Paired.joint_at](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Orbit/Paired.lean) 保留正负两种转移共用的有限抽样。先用原点的转移给出折叠比较，两个外部点簇分别收缩至原点和单位点。严格斜率上界保证比较参数小于一。两端的联合转移也已原生构建。
* 有限次数及转移的新旧原型均只依赖三条标准公理。还需在假定的最高荷上证明固定双窗读数的严格正下界和小剂量消失，由此排除二及以上的最高荷。

## 固定双窗的正响应

[Peak.exists_strong_at](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Peak/Window.lean) 先定双窗到端点的距离，再由真实二点函数在原点发散选窗距及窗宽。[TopPair.bounded_remote](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Orbit/TopPair/Remote.lean) 直接由一次外向返回控制整个有界球上的远列。每个复本按自己分到的远腿数归一，两个次数之和等于原远端总次数。

若最高荷至少为二，[Output.uniform_at](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Orbit/Output/Uniform.lean) 给出同一固定双窗中所有成对站点的共同严格正下界，空读数则由 [Output.empty_zero_at](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Orbit/Output/Zero.lean) 沿外向返回趋零。两项及原齐次接口均通过原生构建和三公理检查。下一步在同一滤子上以正负小剂量消去双窗平均。

## 第四批交付

题面冻结在 [303f77d0](https://github.com/ACACIA0047/constructive-qft--comparator/blob/303f77d0765103047949a6f852407107f8819ab6/QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Growth/Challenge.lean)。[Growth.Result](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Growth/Result.lean) 两条原声明的输入均只有给定的全格概率律和 $β_χ$ 自由态假设。

* `charge_two_power_bound` 的指纹为 `580cf72b64ab38d1`。对每个正整数 $R$，轴向真实二荷核的平方根相对 $X_R/R^3$ 至少衰减一个正幂。
* `box_and_bubble_growth` 的指纹为 `f52f88ba605a3b78`。对每个 $R\ge2$，前缀最大值 $H_R$ 有正幂下界，在指定半径 $R$ 的平方泡图有两倍指数的下界。没有把前缀最大值替换为末项，泡图用普通点积的平方。

[Output.decay_at](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Orbit/Output/Decay.lean) 在同一双窗上作两符号试验。固定内向容量和整组远腿的比较常数，再取剂量与远端半径。近对由盒界和四分尺度的收缩估计控制，分离三点在截断后计价。逼近误差只须小于剂量平方。[SelectedAt.zero_two](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Orbit/Output.lean) 将平均趋零与统一正下界合并，排除二及以上的最高荷。[Growth.power](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Growth/Power.lean) 因此与反设所选同一复返样本上的二荷正性矛盾。

原生 Lean 严格构建通过。逐条按冻结题面完整类型作独立调用，原生声明核验确认两条均无未注册证明洞，只依赖 `propext`、`Classical.choice`、`Quot.sound`。含私有导入的 5682 项工程闭包齐全，其中 112 项为本批 Growth 模块，无 `Challenge`。前三批五个旧声明也已分别按各自的原型与三公理复核。未运行 Comparator。

题面端已按原型验收两项，记录见 `17030d8`。第一条在当前题面仓的指纹为 `a48be61ed0cf3593`，差异来自 `phase`、`axis` 共享的 `NeZero` 辅助证明。题面端用内核确认了定义相等，两份指纹均保留。

## 第五批二荷指数

题面冻结在 [f7f5209a](https://github.com/ACACIA0047/constructive-qft--comparator/blob/f7f5209a29900641709cecced7c4045ea35e466d/QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Challenge.lean) 的 `Planar.IntegerCharge.Exponent.charge_two_exponent`，指纹 `f8dcf6d2b0ab1a4b`。依[二荷指数与独立宽度](../input/README.md#二荷指数与独立宽度)取 `3b907965` 及实际引用。[Definition](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Definition.lean) 仅衔接前三份已有定义。[Magnetic](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Magnetic.lean) 一次选定复二点系数为一的全弱极限，沿用第二批的严格维数范围。

* [Floor.Result](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Floor/Result.lean) 已证，对每个 $\varepsilon>0$ 有无穷多个 $j$ 使轴向二荷振幅至少为 $2^{-(3/2+\varepsilon)j}$。这里按 t213 提示，将[双臂比较 (2)](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/3b907965a663798ffa054ed0b84536da2744d4a2/research/ising-to-o-n/work/embedding/association/endless.md) 用于两个有限体积桥。保留互不相交的词，真空配分比使后读桥的逐词权重不减。两桥相交的损失至多是两份一访读数乘积的和。若否定上述结论，归一化后每份读数均由两个端点平移的同一平方可和函数控制。先取固定大横移使损失小于配对的一半，再把桥长送至无穷。横向的 Ginibre 比较和两端同时远离的访问上界使归一化四点趋零，矛盾。
* [Log.Result](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Log/Result.lean) 已将任意整数尺度比的一致幂次和所有方向的二荷指数归约到固定二进间距的对数增量估计。固定间距的阈值可以随间距变化。按固定块长拼接后允许小半径有界。正性由第四批给出，上界保留取等。
* [Continuum](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Continuum.lean) 已将首零点亏损归约到四窗界。用第一对窗组成重复测试，在两宽独立趋零时配对趋于一。交错级数的前四项将首零点相对亏损夹在四点读数的 $1/48$ 倍与两倍之间。

上述三项及归一化选择均已严格原生构建并核对三公理。第五批余下固定间距增量和连续场四窗界，正在处理同号裂腿的两端比较。

## 两团的逐点上界

[Split.upper](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Split/Upper.lean) 用同一组常数覆盖远端重合、单端点裂和两端不同宽度的点裂。两端点裂给出 $d_r d_s U\le C b_R^2$。在 $d_R/d_r$ 小的分支，用同一中间壳中的两访消去和同号三角控制两端。另一分支逐腿使用普通二点与单端读数的上界。[Split.mono](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Split/Monotone.lean) 给出二进尺度 $i\le j$ 时 $d_{2^j}\le C d_{2^i}$。两项及其上游均通过原生严格构建，公理核验通过。下界只要求正窗平均，目前在处理指定负腿的标记。

## 指定负腿的访问

[Mark.exposure](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Mark/Result.lean) 在同一个有限自由盒内，用两种带标签的连接之和表示真实四点。先读通往指定负腿的路径，另一条路径按所余半径的实际二点函数加权。二者交换次序后，用三次标记的奇次时间矩控制任意三个分离读数，重合的两条正腿仍保留两种接法。只在有限多个一阶读数的下界里使用自由极限。[Mark.reverse](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Mark/Exchange.lean) 交换一枚远腿后保留每个被标记点的二荷费用。两条均已严格构建并核对三公理，剩下估计近区的三标记荷表，再逐团求和。

## 三次近访

[Triple.bound](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Triple/Result.lean) 保留同一远端对的实际费用 $L$。一端重合取 $b_R^2/d_r$，两端分离取 $b_R^2/(d_r d_s)$。[Price](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Triple/Price.lean) 把第二批同一尺度的估计用在局部半径，故只要求该处的普通盒和与二荷纪录。三次访问的距离有界时保留两枚远腿的实际伙伴，其他距离先插入辅助短偶极，再把一枚远腿交换出去。原来两枚远腿重合的定理仍按旧原型通过。[Panel](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Triple/Panel.lean) 的三个采样盒在选择远腿之前确定。已对上述估计严格构建和核对三公理，并回查受影响的旧模块和原声明。接下来在两个团上分别求和，再传递固定间距的极限。

## 独立半径的盒下界

[Box.lower](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Box/Result.lean) 先在一团求和并保留另一团的真实对角读数，再交换两团，累加先前的单团下界。只在两个内半径要求同一组纪录常数，外半径无须二荷纪录。误差先按对角常数选定，半径与宽度比均可变。

[Gap.select](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Gap/Record.lean) 在 $13/8$ 倾斜下从轴向下界得到任意长的某个固定间隔，具有无穷多同距纪录对。[Gap.complete](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Gap/Block.lean) 已将 $7/4$ 倾斜下全半径的纪录界归约到该固定间隔的全列读数。这里直接用三访后保留的远端费用，毋须先推广粗下界。两项和双盒估计均通过严格构建与三公理核验。剩余工作是以同一采样读数给出固定间隔的比较与两个独立宽度的连续场界。

## 第五批交付

[Result](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Result.lean) 已完成题面 `f7f5209a` 的 `charge_two_exponent`。[Sample](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Sample/Result.lean) 在两个不同中心分别选正窗，各自允许两枚独立光滑测试。固定间隔的全列比较补全全半径纪录，随后对任意两个独立宽度求界。[Limit](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Limit.lean) 在同一个复场单位下给出一个正的 $α$，同时控制轴向荷比、二荷二点和连续场四点，保留 $2Δ+α≤3/2$。

已核对原声明逐字相同、完整原型调用、三公理及含私有导入的 5809 个本仓模块。其中 118 个属于本批目录，无缺项、无题面导入，原生检查未见未注册空洞。登记指纹 `f8dcf6d2b0ab1a4b`，解答仓读数 `aec761f4683fcc3b`，沿用第四批已核实定义相等的 `phase` 和 `axis`。将题面这两条、荷型、增长量和指数定义另置命名空间，三组结论均可用 `rfl` 对齐，完整题面可直接应用本定理。题面端在 `b12f8da5` 原生验收 `a2206ca7`，确认差异仅为两条定义共用的三项 `NeZero` 辅助证明。

## 第六批强融合

冻结题面 `e1120feec9837953f75eba710233bc4132486449`，`Exponent.Fusion.charge_two_fusion`，指纹 `4e9001c508993db1`。数学来源为 `20ad64bd74ce468d408790c0d181a636ea198ae7` 的 `pole/asymptotic.md`、`pole/strong.md` 和 `several.md` 及其引用。共用第五批的复磁单位、场律和 $α$，保留 $D_2=3/2$ 的可能性。

[Pointwise](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Fusion/Pointwise/Read.lean) 把第二批的格点极限与重构核的实分量展开相认。普通自旋部分已证任意符号的分离矩、解析性、变换律和[反射正性](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Fusion/Pointwise/Positive.lean)。[Construction.isFusion](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Fusion/Construction.lean) 已将其余题面归约到同一自旋读数上的独立点裂极限、反射范数一致正下界、解析性和各阶中心导数收敛。[Strong](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Fusion/Basic/Strong.lean) 在两组位移的联合极限里先固定一侧，恢复距离平方中的两个交叉项。[Covariance](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Fusion/Basic/Covariance.lean) 用时间 $1/2$ 处单个词的反射范数固定正系数。上述归约已严格构建和核对三公理。尚未完成点裂极限本身，先处理四点的全尺度上界和中介内积。

## 四点与远端

[Quad.upper](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Fusion/Quad/Upper.lean) 已从原格按两个独立的固定宽度选取二进间隔。四个异号距离在 $[r/2,4r]$ 时，得到 $C r^{-2D_2}|x-y|^α |u-v|^α$ 一致上界。这里只在分离点读取真四点。

[Quad.single](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Fusion/Quad/Single.lean) 允许两枚远腿的距离比任意大。固定第一条近腿为锚，除以它到两枚远腿的二点乘积，[三角不等式](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Fusion/Quad/Triangle.lean) 的系数保持为一。沿径向逐次倍增，正指数 $α$ 使代价按公比 $2^{-α}$ 求和。严格构建和三公理核验已通过。下一步为 `pole/gram.md` 的中介内积及三因子比较。

## 中介内积

[Gram.Entry](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Fusion/Gram/Entry.lean) 由共同边重数的定向恒等式给出有限图、自由态和原格归一化后的正半定矩阵。两份四点、八点读数共用十二次幂的单位。[Gram.Compare](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Fusion/Gram/Compare.lean) 用额外一条二点交换保留近团的两枚腿，再对另一团用六点交换；反向应用第二批的中性分组比较。在 `Price` 与 `Costs` 逐项估计下得八点与两个四点乘积之差的绝对值至多 $8K(b/a)LR$。同壳时仅需[原格上界](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Fusion/Gram/Diagonal.lean)，不要求两枚中介彼此分离。本组通过严格构建、三公理与导入核查。尚需填入各尺度的费用，平均两枚中介，提取有序三因子。

## 同壳与分壳

[Estimate.book](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Fusion/Estimate/Book.lean) 允许任意两团宽度与宽度比，只要求异号距离有共同正下界。[Costs](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Fusion/Estimate/Costs.lean) 将这个上界与单窄团估计代入三层尺度，保留外团自己的宽度。对于同壳的两枚中介，[moving_tie](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Fusion/Estimate/Tie.lean) 用固定第三点取原格极限，随后移动第三点，得到同号重复时的四点零极限。这个步骤只要求极限中的异号各点不同。[diagonal](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Fusion/Estimate/Uniform.lean) 因而能在同壳紧集上统一控制八点项。[off_diagonal](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Fusion/Estimate/Separated.lean) 处理全部位置分离的交叉项。已通过共锁严格构建、三公理及导入核查。

接下来在固定小窗上平均中介并归一化。单端首项拟用 `pole/asymptotic.md` 的秩一比较，有限组先送外端再按逆序送中间各组。固定零尺度的中介可与两个弱均值组成三阶正半定矩阵，代替构造不变投影。

## 有序三因子

[Ordered.ordered](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Fusion/Ordered/Factor.lean) 在任意固定形状范围内给出 `pole/asymptotic.md` 的有序三因子主项，点态余项至多 $C_H(s/t)^{2Δ}$。[Fee](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Fusion/Ordered/Fee.lean) 消去两端和两个中介的全部幂因子。[Diagonal](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Fusion/Ordered/Diagonal.lean) 将同一尺度的原格上界化为对应的四点费用乘积，允许两中介重合。本组严格构建、三公理及导入检查通过。下一步对固定概率窗取有限加权和，用磁场四阶矩直接支付同壳普通配对。

## 固定概率窗的正核

[Window.kernel](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Fusion/Window/Kernel.lean) 给出两个固定外端之间全部中介标签共用的正半定核。每个固定光滑窗先按两枚独立测试在原格上取样，保留所有对角项，再令格距趋零。[Energy](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Fusion/Window/Energy.lean) 以同一个磁场四阶矩控制同壳费用，无需二荷核在端点可积。[Cross](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Fusion/Window/Cross.lean) 只取有序三因子在两个窗口支集上的值域。该组已严格构建，核对三公理和导入。下一步是有序弱极限的交换、四点族的局部一致性和每个开片上的正读数。

## 中介弱极限

[Weak.extract](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Fusion/Weak/Extract.lean) 将有界正半定核实现为实 Hilbert 空间中的内积。每个标签沿自己的超滤取弱极限，所得 Gram 核仍然对称正半定，每一项都是原内积的有序二重极限。[Weak.moving](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Fusion/Weak/Moving.lean) 已把单端四点族沿任一超滤的极限推广到两边的形状同时移动，得到该极限对形状连续。[Weak.full](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Fusion/Weak/Last.lean) 将无子列的极限归约到这些读数的唯一性。本组已通过严格构建、三公理及导入核验。下一步用两种取极限的顺序导出秩一关系，另从正窗证明稠密性。

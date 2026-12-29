# 三维 XY 应力张量的证明记录

[形式化路线图](../formalization.md#应力张量) · [连续定义](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Definition/Continuum.lean) · [格点定义](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Fixed/Construction/Definition.lean)

固定同一个 `IsConformalScalingLimit ν S z μ M W K Δ`。三个目标依次是 `exists_stress_tensor`、`exists_lattice_stress_tensor`、`exists_constant_normalization`，题面类型指纹为 `29bce82407c747e8`、`917e47575f11a90f`、`13421a59a3cbb6e3`。三项定理已在冻结定义下通过本机 Lean 内核核验。每一项都以给定的共形磁极限为前提。[无前提总定理](STATE.md#条件总装)还须构造这一极限并完成分类。

## 核验进度

[临界态分隔](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Window/Ramp/Shell/Result.lean)（`2d731daf5`）给出 `nine_free`、`average_free` 和 `single_free`。[连续应力](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Continuum/Existence.lean)（`2d33155d7`）与[固定格步及常数定标](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Fixed/Construction/Existence.lean)（`17ce35100`）已消去题面外的估计。给定共形磁场极限，每组充分大的固定半径都可取同一份定标，适用于该磁场的全部连续应力代表。

公开仓的旧重构使用另一组定义，连续应力的递归指纹与冻结版本有差异。[联合重构转换](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Definition/Joint.lean)及[连续](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Continuum/Joint.lean)、[格点与常数定标](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Fixed/Construction/Joint.lean)入口保留同一份见证。以冻结定义为基底，将三条 `_of_joint` 及其依赖分成 36 段，依次送入 Lean 内核。12,207 个项目模块中用到的 111,597 个声明有 471 个已由基底提供，另 111,126 个经内核检查后写入分段文件。核验时另给七条中间引理提供同型的精简证明，以控制内存。替换前逐条核对完整类型和宇宙参数，精简证明也在原声明名下经过内核检查。

读回全部分段后，按原名复查三条定理的证明项，递归类型指纹均相符。另从冻结源码提取三条声明原文，以已验定理逐条证明，并核对完整类型表达式相同。三项的公理依赖均为 `propext`、`Classical.choice` 和 `Quot.sound`。检查没有导入题面中的待证声明。

## 连续插入

[连续张量](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Continuum/Result.lean)中的 `tensor_of_nonzero_shear` 在题面之外只用两项输入。第一项是标准柱的扭转曲率上界 `Current.BoundedTwist`。第二项是四点剪切平方在 $0<h<1$ 上的下确界非零。结论包含所有阶的混合核、单插入的重叠窗极限和完整 Ward 等式。这个构造无需先选定格点模板。

[组装](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Continuum/Assembly.lean)中的 `tensor_of_splitting` 用同一份磁核延拓、混合核共形性、点裂、单插入和 Ward 等式。由此推出题面的全部定标。

* [三点](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Geometry/ThreePoint.lean)用局部伸缩与实分量单位协方差，定出每对实磁腿的系数。对同色是 $-3\Delta/(8\pi)$，异色为零。
* [二点](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Geometry/TwoPoint.lean)在已有应力旁再裂一对磁腿，六向重构给出 $C_T=9\Delta^2/(64\pi^2B)$。[正性](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Positivity.lean)用一个正时间对角差词的反射平方固定符号。三点公式排除零分母。
* [四点剪切](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Shear.lean)把径向构型送到固定外腿、内宽度 $h^2$，由同一个三点读数确定 $K_4$ 的剪切极限。
* [唯一性](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Insertion/Unique.lean)比较具有同一个 $K,\Delta$ 的两份构造。得到 $B$ 相同，$G$ 在互离位置逐词相同，$T$ 在紧支测试上相同。重合点的核值留作任意。
* [接触](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Insertion.lean)从磁矩的紧支密度和相似协变得到每个正宽度的可积性。用互离极限和删去碰撞区的有号积分尾界构造规范插入。[Ward](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Ward.lean)用两个小窗的上界从磁窗互离推广到任意重叠。

## 磁核构造

* [径向剪切](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Shear/Bound.lean)直接从给定的场、自由态及原磁格点输入证明 `Shear.square_tendsto`。$B$ 是 $K_4$ 剪切平方在 $0<h<1$ 上的下确界。用磁点词的 [Hilbert 空间实现](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Insertion/Radial/Space.lean)、[角向估计](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Shear/Angle/Local.lean)和[径向能量积分](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Shear/Energy.lean)控制非负平方。这里没有先设 $B>0$。
* [高阶角向分量](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Inversion/Result.lean)的消失和[单枚应力的一致点裂](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Shear/Uniform.lean)在相同输入下成立。[两类反足归一化](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Fixed/Construction/Start/Normalization.lean)只另用 $B\ne0$。权重和方向取自冻结题面，格点剪切的非对角元为 $1/2$。
* [单个张量位置](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Gap/Magnetic.lean)的测试值用纯磁核定义。用于[三次比较](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Gap/Standard.lean)的 `Single` 条件不涉及带多个张量位置的核。[原始测试](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Gap/Bare.lean)令六向点裂前因子为一，避免在证明非零前用 $B$ 作除数。
* [多重点裂](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Multiple/Limit.lean)允许每个张量位置分别选用正宽度，并在互离紧集上对全部位置导数取极限。[再裂一对](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Multiple/Kernel/Split.lean)时，先令旁观对宽度趋零，再送新宽度趋零。[混合核](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Multiple/Kernel.lean)的共形性和点裂对任意参数 $B$ 成立。只有恢复 Ward 的绝对定标才用到四点剪切非零。
* [接触极限](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Ward/Contact.lean)直接从给定磁场的中心尾界恢复规范插入。`ward_of_shear_limit` 只要求混合核延拓了磁核、满足共形与点裂，且分裂系数用到的 $B$ 正好是非零剪切极限。
* [双窗探测](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Shear/Net/Result.lean)用局部磁观测量的分层支撑、对称性和范数估计给出 $|D|\le L\sqrt B$。对于非零平移响应 $D$，可由此排除 $B=0$。[格点网格](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Shear/Net/Assembly.lean)把这个任务归约到局部配对极限、响应估计和跨尺度衰减。三项估计尚未全部闭合。

## 固定模板

* [立方投影](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Projection.lean)证明指定对角差、剪切模板均为可容许读数。支撑半径为实际格步数 $R$，磁单位固定为 $z(1/R)$。这里没有指定最近邻一圈。
* [校准](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Calibration/Result.lean)由 `FiniteComparison` 与 `TemplateStart` 推出完整 `Calibrated`。可选两个不同的充分大固定半径，共用正的余量指数和格步门槛。
* [分离](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Separated/Criterion.lean)把任意阶差商的互离紧集一致收敛化为基本宽度的零阶移动中心收敛及局部差商上界。包含固定宽度、增长宽度和在门槛以上振荡的宽度。
* [接触](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Contact/Tail.lean)从分离收敛、同一个截断下的连续与格点有号尾界得到重叠磁窗上的极限。只需对基本宽度证明两类共用宽度的估计。
* [原格混合核](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Reference/Polarization.lean)在倒整数格距上用固定模板测试全部极化。由移动互离中心的参考极限，得到置换、槽线性、对称和无迹。[反射正性](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Reflection.lean)来自同一自由态的轴镜面反射。[守恒](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Conservation/Main.lean)还用主协变和互离光滑性。
* [固定模板重构](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Word/Reconstruction.lean)从 `Calibrated`、`FiniteComparison`、`TemplateStart` 及磁点与盒壁的预测界，由应力槽数归纳推出参考词收敛及任意混合点裂。再用[解析延拓](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Separated/Calibrated.lean)和差商极限处理全部宽度。
* [标准柱曲率上界](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Dyadic/Twist/Main.lean)推出两侧壁的有限图配分比、任意外部配置的钉扎界和自由预测比较。结合[单臂](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Shell/Arm.lean)、[细管](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Thin.lean)及[小洞](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Reflection/Truncation.lean)，可分别控制磁标记、删去细管和恢复被挖去的邻域。
* [有号中心尾界](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Contact/Twist.lean)从同一扭转界及模板估计出发。经[固定正宽度涂抹](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Slice/Integral.lean)和[对角选取](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Slice/Tail.lean)，按先格距、再移除截断的顺序得到连续尾界。它还给出[双小窗界](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Insertion/Small.lean)。[三腿融合](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Fusion.lean)与[极点通量](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Ward/Residual.lean)把 Ward 等式化到局部平移。

## 常数定标

[常数换元](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Normalization.lean)中的 `IsLatticeStressTensor.constant_iff_tendsto` 使用同一份格点实现。只要两个实测因子收敛到正常数，所有分离差商和接触极限都保留。增长模板的额外比值是 $l_c/w_c(R)$。实测等式和共同门槛保留在原校准中。

* [二进求和](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Dyadic.lean)要用相邻尺度的加权系数误差以及响应乘积趋于一。只对前一个误差要求二进可和。
* [反足检验](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Word/Test.lean)只检查倒整数列的两个三点读数，自动确定正号。也可以用[裸模板的横向平方](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Word/Comparison.lean)检测常数存在性。同一状态上不同实现的实测因子比有正常数极限。
* [格胞响应](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Fixed/Construction/Constant.lean)把 `CellResponse` 中的局部二进估计和无散 Ward 极限转为同一校准上的两个极限常数。另由[平移检验](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Response/Nonzero.lean)排除两种投影都太小的情况，[三次非零](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Gap/Zero/Nonzero.lean)从中给出一个末墙预测恰为一的局部列。

## 壳层观测

[公共定标](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Fixed/Construction/Average.lean)（`1a8f62968`）将同一组磁极限见证下的构造分成两步。

* `continuum_of_average` 在题面之外只用 [Shell.Average](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Window/Ramp/Shell/Definition.lean)。该估计控制有限体积中读入高斯面板以后，内外两侧的条件互信息对面板高度的积分。由此得到严格正的剪切值及规范连续张量。
* `calibrations_of_average` 再用 [NineStep](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Dyadic/Displacement/Report/White/Predict/Budget.lean)。两型半径可各自在同一门槛以上选择。先固定校准和常数，再对给定磁极限的任意连续应力代表同时得到格点实现和常数定标，包含接触极限。

[标准柱曲率](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Current/Twist/Result.lean)已无条件证明。[磁腿碰撞](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Gap/Free/Multipole.lean)（`bd609c2d`）从反射正性、谐和展开和端点后裔的强极限消去多极项。[不可见部分](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Gap/Tower/Charge.lean)（`19a68da9b`）因此满足端点检验。剪切非零且有单盒预测时，`Charge.gap` 给两型在三次以上的共同正间隙。

[原格网格](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Window/Ramp/Shell/Origin.lean)可在选定磁极限以前确定。[全格预测](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Window/Ramp/Shell/Endpoint.lean)和[有限盒壳层平均](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Window/Ramp/Shell/Complete.lean)分别使用该网格上的全格替换与有限体积替换。还需证明整张报告的这些替换估计。

## 读数归约

[读数](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Fixed/Construction/Reading.lean)中的 `MagneticComparison.readings` 在原题之外使用三项输入。它先证明剪切严格正，再为任意两个充分大的格点半径构造同一个校准、混合核及规范插入，得到所有分离极限和接触极限。

* `Current.BoundedTwist` 是标准柱扭转曲率一致有界。
* [磁测试比较](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Fixed/Construction/Field.lean)中的 `MagneticComparison` 要求两种立方分量在三次上的不可见闭包，以及某个高于三的次数以内，分离测试上出现的极限能用单个原始点裂读数表示。
* `CellResponse` 要求在本场上构造满足两型局部估计及格胞平移响应的微观张量列。[几何网格](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Dyadic/Grid.lean)提供局部估计。[局部展开](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Response/Local/Result.lean)给出其余响应的充分条件。

[完整 Ward 等式](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Ward/Result.lean)中的 `ward_of_splitting` 从分离核、点裂、三点、中心尾界和插入推出局部平移定标及任意重叠磁窗的等式。局部平移通量不再需要作为额外前提。

[常数版总装](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Fixed/Construction/Result.lean)中的 `constant_of_magnetic_comparison` 在题面和上述三项输入下给出全部见证。更强的 `MagneticComparison.fixed_radii` 允许把两种极化的半径分别固定在共同门槛以上的任意整数。剪切值和插入与半径选择无关。三项输入尚未全部从题面推出。

[有限格点行列式](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Visible/Wall.lean)在标准柱扭转界下给出各能带所需的统一估计。由[端点极限](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Visible/Endpoint.lean)和[径向谱](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Visible/Volume/Spectrum.lean)得到有限能带的维数界和正时间径向演化的紧性。

各批次按模块作 Lean 严格增量检查并审计导入闭包，禁止导入 `Challenge`。已核的安全声明只依赖 `propext`、`Classical.choice`、`Quot.sound`。

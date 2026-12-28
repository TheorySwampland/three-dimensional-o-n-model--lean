# 三维 XY 应力张量的证明记录

[形式化路线图](../formalization.md#应力张量) · [连续定义](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Definition/Continuum.lean) · [格点定义](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Fixed/Construction/Definition.lean)

固定同一个 `IsConformalScalingLimit ν S z μ M W K Δ`。三个目标依次是 `exists_stress_tensor`、`exists_lattice_stress_tensor`、`exists_constant_normalization`，题面类型指纹为 `29bce82407c747e8`、`917e47575f11a90f`、`13421a59a3cbb6e3`。三者都尚缺原格估计或构造。已证的条件结论按实际前提列在下文。

## 连续插入

[组装](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Continuum/Assembly.lean)中的 `tensor_of_splitting` 用同一份磁核延拓、混合核共形性、点裂、单插入和 Ward 等式。由此推出题面的全部定标。

* [三点](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Geometry/ThreePoint.lean)用局部伸缩与实分量单位协方差，定出每对实磁腿的系数。对同色是 $-3\Delta/(8\pi)$，异色为零。
* [二点](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Geometry/TwoPoint.lean)在已有应力旁再裂一对磁腿，六向重构给出 $C_T=9\Delta^2/(64\pi^2B)$。[正性](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Positivity.lean)用一个正时间对角差词的反射平方固定符号。三点公式排除零分母。
* [四点剪切](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Shear.lean)把径向构型送到固定外腿、内宽度 $h^2$，由同一个三点读数确定 $K_4$ 的剪切极限。
* [唯一性](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Insertion/Unique.lean)比较具有同一个 $K,\Delta$ 的两份构造。得到 $B$ 相同，$G$ 在互离位置逐词相同，$T$ 在紧支测试上相同。重合点的核值留作任意。
* [接触](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Insertion.lean)从磁矩的紧支密度和相似协变得到每个正宽度的可积性。用互离极限和删去碰撞区的有号积分尾界构造规范插入。[Ward](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Ward.lean)用两个小窗的上界从磁窗互离推广到任意重叠。

## 固定模板

* [立方投影](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Projection.lean)证明指定对角差、剪切模板均为可容许读数。支撑半径为实际格步数 $R$，磁单位固定为 $z(1/R)$。这里没有指定最近邻一圈。
* [校准](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Calibration/Result.lean)由 `FiniteComparison` 与 `TemplateStart` 推出完整 `Calibrated`。可选两个不同的充分大固定半径，共用正的余量指数和格步门槛。
* [分离](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Separated/Criterion.lean)把任意阶差商的互离紧集一致收敛化为基本宽度的零阶移动中心收敛及局部差商上界。包含固定宽度、增长宽度和在门槛以上振荡的宽度。
* [接触](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Contact/Tail.lean)从分离收敛、同一个截断下的连续与格点有号尾界得到重叠磁窗上的极限。只需对基本宽度证明两类共用宽度的估计。
* [原格混合核](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Reference/Polarization.lean)在倒整数格距上用固定模板测试全部极化。由移动互离中心的参考极限，得到置换、槽线性、对称和无迹。[反射正性](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Reflection.lean)来自同一自由态的轴镜面反射。[守恒](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Conservation/Main.lean)还用主协变和互离光滑性。

## 常数定标

[常数换元](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Normalization.lean)中的 `IsLatticeStressTensor.constant_iff_tendsto` 使用同一份格点实现。只要两个实测因子收敛到正常数，所有分离差商和接触极限都保留。增长模板的额外比值是 $l_c/w_c(R)$。实测等式和共同门槛保留在原校准中。

* [二进求和](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Dyadic.lean)要用相邻尺度的加权系数误差以及响应乘积趋于一。只对前一个误差要求二进可和。
* [反足检验](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Word/Test.lean)只检查倒整数列的两个三点读数，自动确定正号。也可以用[裸模板的横向平方](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Word/Comparison.lean)检测常数存在性。同一状态上不同实现的实测因子比有正常数极限。

## 后续入口

仍需在给定磁极限上构造共同的混合核，证明原格有限盒比较、模板起始估计、互离极限和碰撞尾界，并把真实格点应力的换网与无散 Ward 响应接入常数定标。相关模块通过 Lean 严格单文件增量检查，核对导入闭包不含 `Challenge`，只使用 `propext`、`Classical.choice`、`Quot.sound`。分项结论保留其数学前提。

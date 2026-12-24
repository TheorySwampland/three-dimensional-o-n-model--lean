# 零场刚度与横向振幅

目标是 [Definition](../../../ONModel3D/StatisticalMechanics/Stiffness/Definition.lean) 的 `ResponseLaw` 与原声明 `stiffness_law`。题面版本为 `e769ab6dff60597937133870caa45190b661c19d`，声明指纹 `5c8fc96260eadcf9`。[SpinSpectrum](../../../ONModel3D/Definition/SpinSpectrum.lean) 与 `Definition` 除导入路径外逐字相同。

## 分解

记 $m=m_*(\beta)$，$\nu$ 为磁化长度取最大值的平移不变 Gibbs 态，$T$ 为反对称生成元，$\widehat{\mathcal K}$ 为键中点约定下的扭转谱，$A$ 为横向自旋振幅。

1. **谱的正则性。** 坐标面与面对角面的反射正性给出离零连续的谱，自旋谱受 $C/|k|^2$ 控制，扭转谱有界，且两者在每个小尺度上有同一连续模。
2. **自旋振幅。** 由已证的横向自由场极限和第 1 项得到 $|k|^2\widehat C(k)\to A(I-ee^{\mathsf T})$。
3. **各向同性。** 扭转谱守恒，其低动量极限为 $\rho_T(\delta_{ij}-k_ik_j/|k|^2)$。
4. **Ward 恒等式。** $\rho A\ge m^2$。
5. **取等。** $m>0$ 时 $\rho_T=(m^2/A)|Te|^2$，固定 $e$ 的旋转系数为零。
6. **零磁化。** $m=0$ 时 $\rho_T=0$。
7. **连续性。** $\rho$ 与 $A$ 各为一族连续量的下确界，故上半连续，结合 $\rho A=m^2$ 与 $m$ 的连续性得到两者连续。
8. **XY 自由态。** 自由态是各相的混合，单位平面扭转在每个相上系数相同。

第 5、6 项是主要的数学输入，其余各项由反射正性、已有的场极限和相分类得到。

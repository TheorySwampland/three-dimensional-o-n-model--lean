# 零场刚度与横向振幅

[Result](../../../ONModel3D/StatisticalMechanics/Stiffness/Result.lean) 的 `stiffness_law` 完整证明原声明，对每个 $N\ge2$ 成立，没有附加假设。题面版本为 `e769ab6dff60597937133870caa45190b661c19d`，声明指纹 `5c8fc96260eadcf9`。[SpinSpectrum](../../../ONModel3D/Definition/SpinSpectrum.lean) 与 [Definition](../../../ONModel3D/StatisticalMechanics/Stiffness/Definition.lean) 除导入路径外与题面逐字相同。

记 $m=m_*(\beta)$，$\nu$ 为磁化长度取最大值的平移不变 Gibbs 态，$e$ 为磁化方向，$A$ 为横向自旋振幅，$\rho_\Pi$ 为单位平面 $\Pi$ 转动的响应系数，$a=|\mathrm{pr}_\Pi e|$。

自有稿指 `d2f15a3` 的 `work/`。下列目录都在 `ONModel3D/StatisticalMechanics/Stiffness/` 下。

## 归约

1. 坐标面与面对角面的反射正性给出自旋谱和扭转谱：离零连续，各小尺度有同一连续模（`Spin/`、`Twist/`）。由此得到同一态上的横向振幅 $A$（`Amplitude/`）。
2. 扭转谱守恒，低动量极限为 $r(\delta_{ij}-k_ik_j/\lvert k\rvert^2)$，$r\ge0$（`Isotropy/`）。
3. 局部旋转恒等式给出 $\rho_\Pi A\ge(ma)^2$（`Ward/`）。
4. 双线性与旋转协变把一般生成元化到坐标平面。XY 自由态与各相有同一扭转核（`Generator/`）。
5. $\rho$ 与 $A$ 上半连续，结合 $\rho A=m^2$ 与 $m$ 的连续性得两者连续（`Continuity/`）。
6. [Assembly](../../../ONModel3D/StatisticalMechanics/Stiffness/Assembly/Result.lean) 把原声明归结为两项：零磁化时响应为零，以及有序相的 $\rho_\Pi A\le(ma)^2$。固定 $e$ 的旋转由倾斜平面的上界极化得到，系数为零。

## 零磁化

[Null/Result](../../../ONModel3D/StatisticalMechanics/Stiffness/Null/Result.lean) 的 `response_zero_of_null` 合并三种情形。

* $N=2$：扭转核在整面上的绝对和不超过 $\beta\langle s_0\cdot s_{2t}\rangle$（`Plane/`）。高斯极限与已证的增长界矛盾，故 $t\langle s_0\cdot s_t\rangle\to0$（`Planar/`），响应随之为零（`Vanish/`）。这里把 `NonGaussian/` 中的增长界从 $\beta_\chi$ 推广到一切零磁化且磁化率发散的温度，未用自有稿的镜面质量层论证。
* $N=3$：未用的第三色给出闭路增益（`Spectator/`），扭转率与正场刚度作薄板比较（`Slab/`），再用磁化的幂次上界，使逐尺度的下降之和发散（`Deficit/`）。
* $N\ge4$：小转角增益不超过立方体刚度（`Window/`），两个正交平面的荷可以合并（`Merge/`），由此回到态的响应（`Spectrum/`）。

## 有序相

[Pair/Result](../../../ONModel3D/StatisticalMechanics/Stiffness/Pair/Result.lean) 给出 $\rho_\Pi A\le(ma)^2$，按自有稿 `continuity/stiffness.md` 及其所引各页，直接对一切 $N\ge2$ 与倾斜平面证明。

| 内容 | 位置 |
| --- | --- |
| 冻结投影后两套符号的正边界态，截断二点的拉伸指数衰减 | `Frozen/`、`Local/` |
| 标记 Ising 核，无限体积的零场输运恒等式 | `Mark/`、`Color/` |
| 坐标整面的条件独立与反射，面片预测，任意实场下的协方差上界 | `Markov/`、`Predict/` |
| 角流与横向自旋的联合高斯极限，整面预测斜率趋于常数 | `Joint/`、`Orbit/` |
| 离散 Sobolev、薄带迹、填满与绕行 | `Geometry/` |
| 保留集，增角路径，标记势的各阶矩与能量 | `Retain/`、`Walk/` |
| 标记势的空间紧性，环境导数换为真实旋转 | `Compact/`、`Decouple/` |
| 逆矩、局部大偏差、边代表与稀疏权 | `Stem/`、`Span/` |
| 六面起伏截面的误差 $C\sqrt\epsilon$ 与导数预算 $C/\epsilon$ | `Cut/` |
| 外壳能量、源区消均值、薄带平方和 | `Shell/`、`Strip/` |

最后一步取平面一侧紧支的角流减去自旋主项。它的截面预测与平衡后的标记势配对，一方面随 $\epsilon\to0$ 趋于零，另一方面趋于 $(\rho_\Pi-(ma)^2/A)\ell(b)$ 的非零倍数，而 $\ell$ 不恒为零。

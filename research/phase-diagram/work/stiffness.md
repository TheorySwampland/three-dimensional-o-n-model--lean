# 零场刚度与横向振幅

目标是 [Definition](../../../ONModel3D/StatisticalMechanics/Stiffness/Definition.lean) 的 `ResponseLaw` 与原声明 `stiffness_law`。题面版本为 `e769ab6dff60597937133870caa45190b661c19d`，声明指纹 `5c8fc96260eadcf9`。[SpinSpectrum](../../../ONModel3D/Definition/SpinSpectrum.lean) 与 `Definition` 除导入路径外逐字相同。

原声明尚未证完。[Assembly](../../../ONModel3D/StatisticalMechanics/Stiffness/Assembly/Result.lean) 的 `stiffness_law_of_inputs` 把它归结为 `HasInputs N` 的两项，零磁化一项已证，[Null/Result](../../../ONModel3D/StatisticalMechanics/Stiffness/Null/Result.lean) 的 `stiffness_law_of_plane` 只剩有序相一项。

记 $m=m_*(\beta)$，$\nu$ 为磁化长度取最大值的平移不变 Gibbs 态，$e$ 为磁化方向，$A$ 为横向自旋振幅，$\rho_\Pi$ 为单位平面转动的响应系数。

* **有序相的平面上界**：$m>0$ 时，任一平面 $\Pi$ 只要 $a=|\mathrm{pr}_\Pi e|>0$，就有 $\rho_\Pi A\le(ma)^2$。这是 `HasPlaneBound`，对一切 $N\ge2$ 待证。
* **零磁化**：$m=0$ 时一切响应系数为零。对一切 $N\ge2$ 已证。

## 已证

下列目录都在 `ONModel3D/StatisticalMechanics/Stiffness/` 下。

| 内容 | 位置 |
| --- | --- |
| 自旋谱离零连续，受 $C/\lvert k\rvert^2$ 控制，各小尺度有同一连续模 | `Spin/` |
| 扭转谱有界、半正定、守恒，离零连续，各小尺度有同一连续模 | `Twist/` |
| 横向振幅存在、唯一，随旋转协变 | `Amplitude/` |
| 扭转谱的低动量极限为 $r(\delta_{ij}-k_ik_j/\lvert k\rvert^2)$，$r\ge0$ | `Isotropy/` |
| 局部旋转恒等式与 $\rho_\Pi A\ge(ma)^2$ | `Ward/` |
| 双线性、旋转协变、化到坐标平面，XY 自由态与各相有同一扭转核 | `Generator/` |
| $\rho$ 与 $A$ 上半连续，由乘积 $m^2$ 得两者连续 | `Continuity/` |
| $N\ge4$ 且 $m=0$ 时响应为零 | `Null/Four`，用 `Window/`、`Merge/`、`Spectrum/` |
| $N=2$ 且 $m=0$ 时响应为零 | `Planar/`，用 `Plane/`、`Vanish/` |
| $N=3$ 且 $m=0$ 时响应为零 | `Deficit/`，用 `Slab/`、`Spectator/` |
| $3\le N\le4$ 时扭转率与正场刚度的薄板比较，指数 $2/3$ | `Slab/` |
| $N\ge3$ 时未用颜色的闭路增益，允许外场 | `Spectator/` |
| 有限图上的标记 Ising 核与角度输运 | `Mark/` |
| 冻结投影后符号截断二点的拉伸指数衰减 | `Frozen/` |
| 两色环境的无限体积标记核、零场输运恒等式，振幅与两套均值几乎处处为正 | `Color/` |
| 冻结自由距离次线性、两色逆矩、多中心局部大偏差 | `Stem/` |
| 边代表及其权：稀疏尾、能量比较、钉扎与导数尾 | `Span/` |
| 角流的整面预测斜率在各阶矩中趋于常数，且与自旋渐近正交 | `Orbit/` |
| 增角路径到达保留集、标记势的各阶矩与能量 | `Walk/` |
| 标记势沿代表点的 $W^{1,p}$ 界、薄带逼近、遍历替换与均值极限 | `Compact/` |
| 标记势在外壳上的能量随距离衰减，指数 $1/100$ | `Shell/` |
| 正钉扎代价、两套符号条件独立、对数密度的二阶偏导与局部导数尾 | `Local/` |
| 坐标整面的条件独立与反射、面片预测误差 $C/D$ | `Markov/` |
| 任意实场下的协方差上界、同号预测与截面旋转估计 | `Predict/` |
| 角流与横向自旋的联合高斯极限，$N\ge2$，允许倾斜平面 | `Joint/` |
| 两个环境的小磁化障碍、保留集、代表点与绕行权 | `Retain/` |
| 六面起伏截面的预测误差 $C\sqrt\epsilon$ 与导数预算 $C/\epsilon$ | `Cut/` |
| 填满、绕行、离散 Sobolev、薄带迹、分散盒与路径族 | `Geometry/` |

## 待证与接续

所依据的自有稿为 `d2f15a3` 的 `work/`。各目录的 `Statement.lean` 给出所列命题的准确形式，已有文件全部通过检查。

### 有序相的平面上界

按依赖次序排列，前面的命题是后面的输入。

| 目录 | 待证 | 下一步 |
| --- | --- | --- |
| `Decouple/` | `Sensitivity`、`Physical` | 换单点自旋的有限差分已控制，一致矩由 `Walk.moments` 给出，合成即可 |
| `Strip/` | `HasBalance` 的各字段 | 先证 `SmallMeans`，外壳能量用 `Shell.exists_shells` |
| `Pair/` | `LocalPairing`、`HasCut`、`hasPlaneBound` | `Orbit.exists_flow_nonzero` 已给出刚性。`HasCut` 要求同一组截面与权，需把 `Cut/Assembly` 中的权显式保留 |

证完 `hasPlaneBound` 后代入 `stiffness_law_of_plane`，即为 `Stiffness/Result.lean` 中的原声明。

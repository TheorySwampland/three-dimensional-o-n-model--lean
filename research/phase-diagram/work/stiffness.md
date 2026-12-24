# 零场刚度与横向振幅

目标是 [Definition](../../../ONModel3D/StatisticalMechanics/Stiffness/Definition.lean) 的 `ResponseLaw` 与原声明 `stiffness_law`。题面版本为 `e769ab6dff60597937133870caa45190b661c19d`，声明指纹 `5c8fc96260eadcf9`。[SpinSpectrum](../../../ONModel3D/Definition/SpinSpectrum.lean) 与 `Definition` 除导入路径外逐字相同。

原声明尚未证完。[Assembly](../../../ONModel3D/StatisticalMechanics/Stiffness/Assembly/Result.lean) 的 `stiffness_law_of_inputs` 已把它归结为 `HasInputs N` 的两项。

记 $m=m_*(\beta)$，$\nu$ 为磁化长度取最大值的平移不变 Gibbs 态，$e$ 为磁化方向，$A$ 为横向自旋振幅，$\rho_\Pi$ 为单位平面转动的响应系数。

* **有序相的平面上界**：$m>0$ 时，任一平面 $\Pi$ 只要 $a=|\mathrm{pr}_\Pi e|>0$，就有 $\rho_\Pi A\le(ma)^2$。这是 `HasPlaneBound`，对一切 $N\ge2$ 待证。
* **零磁化**：$m=0$ 时一切响应系数为零。$N=2$ 与 $N\ge4$ 已证，$N=3$ 待证。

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
| $3\le N\le4$ 时扭转率与正场刚度的薄板比较，指数 $2/3$ | `Slab/` |
| 有限图上的标记 Ising 核与角度输运 | `Mark/` |
| 冻结投影后符号截断二点的拉伸指数衰减 | `Frozen/` |
| 填满、绕行、离散 Sobolev、薄带迹、分散盒与路径族 | `Geometry/` |

## 待证

所依据的自有稿为 `d2f15a3` 的 `work/`，下表列出页名。

| 目录 | 内容 | 自有稿 |
| --- | --- | --- |
| `Spectator/`、`Deficit/` | $N=3$ 零磁化：第三色的闭路增益，与磁化幂次上界和薄板比较合用 | `uniform-phase-diagram/ordering/{spectator,stiffness-gap,deficit}` |
| `Color/`、`Local/` | 两色冻结环境、无限体积标记核、钉扎代价与局部导数尾 | `continuity/scalar-variance/{transport,adjoint,field,potential}` |
| `Markov/`、`Predict/` | 整面条件独立、面片预测、空轴的同号预测 | `continuity/{glue,real-wick,predict-ward}`、`scalar-variance/aperture` |
| `Joint/`、`Orbit/` | 角流与自旋的联合高斯极限，整面预测的刚性 | `continuity/{ordered-current,orbit-score}` |
| `Retain/`、`Walk/` | 保留集与代表点，增角路径，标记势的矩与能量 | `continuity/road`、`scalar-variance/potential` |
| `Stem/`、`Span/` | 冻结自由距离、逆矩、边代表与权的稀疏性 | `continuity/{stem,span}` |
| `Compact/`、`Decouple/` | 标记势的空间紧性，环境导数与真旋转的替换 | `continuity/{macro-potential,sensitivity}`、`scalar-variance/physical` |
| `Cut/` | 六面起伏截面及导数预算 | `scalar-variance/{mass,average,equality}` |
| `Shell/`、`Strip/` | 外壳能量、源区消均值与薄带平方和 | `continuity/{variable,balance,strip-tail}`、`scalar-variance/shell` |
| `Pair/` | 截面局部配对，得出 `HasPlaneBound` | `scalar-variance/slice`、`continuity/stiffness` |

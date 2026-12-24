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
| $N\ge3$ 时未用颜色的闭路增益，允许外场 | `Spectator/` |
| 有限图上的标记 Ising 核与角度输运 | `Mark/` |
| 冻结投影后符号截断二点的拉伸指数衰减 | `Frozen/` |
| 正钉扎代价、两套符号条件独立、对数密度的二阶偏导与局部导数尾 | `Local/` |
| 坐标整面的条件独立与反射、面片预测误差 $C/D$ | `Markov/` |
| 任意实场下的协方差上界、同号预测与截面旋转估计 | `Predict/` |
| 角流与横向自旋的联合高斯极限，$N\ge2$，允许倾斜平面 | `Joint/` |
| 两个环境的小磁化障碍、保留集、代表点与绕行权 | `Retain/` |
| 六面起伏截面的预测误差 $C\sqrt\epsilon$ 与导数预算 $C/\epsilon$ | `Cut/` |
| 填满、绕行、离散 Sobolev、薄带迹、分散盒与路径族 | `Geometry/` |

## 待证与接续

所依据的自有稿为 `d2f15a3` 的 `work/`。各目录的 `Statement.lean` 给出所列命题的准确形式，已有文件全部通过检查。

### $N=3$ 零磁化

目录 `Deficit/`，自有稿 `uniform-phase-diagram/ordering/{stiffness-gap,deficit}`。`Slab.exists_slab_bound`、`Spectator.spectator_gain_log` 与磁化幂次上界已可直接使用，`Deficit.curvature_le_orthogonal` 代替原稿 (4)。

1. 长柱窗口的增益上界：`Slab.twist_le_pinned` 接 `Outer`、`Embed`、`Column`，还差边界边数与钉扎场总量的计数。
2. 正场态中长柱窗口的曲率下界，误差对场强一致。需要正场态的反射正性与核的三次方衰减，后者把 `Twist` 中只对 `IsPhase` 陈述的引理推广到平移不变且反射正的态。这是剩余最大的一块。
3. 两者合成单步下降，代入 `Deficit.tendsto_of_step`，再仿 `Null/Four` 收尾。

### 有序相的平面上界

按依赖次序排列，前面的命题是后面的输入。

| 目录 | 待证 | 下一步 |
| --- | --- | --- |
| `Color/` | `Transports`，`KernelMean` 的包装 | `free_transport` 沿 `exists_approach` 取极限，先证自由盒核支配内盒核 |
| `Stem/` | `IsSublinear`、`IsFlat`、`IsShallow`、`HasInverseMoments`、`IsLocal` | 由 `exists_apart` 反证自由距离次线性 |
| `Span/` | `HasSlopes`，其余由 `Stem` 的命题组装 | 对 `raised` 验证 `Flows`，再用 `exists_dose` |
| `Walk/` | `Arrives`、`PowerEnergy`、`Compact.Moments`、`Compact.Energy` | 对 `Walks.step_le` 按步数求和，再接 `Retain` 的两环境障碍 |
| `Compact/` | `Represents`、`LowerTail` 的桥接 | 从 `Retain/Result` 转写，注意环境律与原态的换算 |
| `Decouple/` | `Sensitivity`、`Physical` | 换单点自旋的有限差分已控制，补一致矩后合成 |
| `Shell/` | `SmallAverages`、`SmallReplacements`、`SmallSquares`、`Decays` | 核对称性给第一项，再把 `Span` 与 `Retain` 代入 `Posts` |
| `Strip/` | `HasBalance` 的各字段 | 先证 `SmallMeans` |
| `Orbit/` | 真实格点流的 `condSlope` 趋于常数 | 对 `rotation` 验证 `IsTurn`，用 `Joint` 的 `plane_bondSum` |
| `Pair/` | `LocalPairing`、`HasCut`、`hasPlaneBound` | `HasCut` 要求同一组截面与权，需把 `Cut/Assembly` 中的权显式保留 |

两项都证完后，把 `HasInputs N` 填入 `stiffness_law_of_inputs`，写成 `Stiffness/Result.lean` 中的原声明。

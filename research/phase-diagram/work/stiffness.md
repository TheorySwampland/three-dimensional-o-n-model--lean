# 零场刚度与横向振幅

目标是 [Definition](../../../ONModel3D/StatisticalMechanics/Stiffness/Definition.lean) 的 `ResponseLaw` 与原声明 `stiffness_law`。题面版本为 `e769ab6dff60597937133870caa45190b661c19d`，声明指纹 `5c8fc96260eadcf9`。[SpinSpectrum](../../../ONModel3D/Definition/SpinSpectrum.lean) 与 `Definition` 除导入路径外逐字相同。

原声明尚未证完。[Assembly](../../../ONModel3D/StatisticalMechanics/Stiffness/Assembly/Result.lean) 的 `stiffness_law_of_inputs` 已把它归结为 `HasInputs N` 的两项。

记 $m=m_*(\beta)$，$\nu$ 为磁化长度取最大值的平移不变 Gibbs 态，$e$ 为磁化方向，$A$ 为横向自旋振幅，$\rho_\Pi$ 为单位平面转动的响应系数。

* **有序相的平面上界**：$m>0$ 时，任一平面 $\Pi$ 只要 $a=|\mathrm{pr}_\Pi e|>0$，就有 $\rho_\Pi A\le(ma)^2$。
* **零磁化**：$m=0$ 时一切响应系数为零。

## 已证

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
| $N=2$ 时扭转核在整面上的绝对和不超过 $\beta\langle s_0\cdot s_{2t}\rangle$ | `Plane/` |
| 整面和为 $o(1/t)$ 时响应为零 | `Vanish/` |
| $N=2$ 且 $m=0$ 时 $t\langle s_0\cdot s_t\rangle\to0$，响应为零 | `Planar/` |

## 待证

1. $N=3$、$m=0$：第三色的闭路增益与薄板比较，结合已证的磁化幂次上界。
2. 有序相的平面上界：两色冻结环境、标记路输运、截面预测刚性与薄带配对。

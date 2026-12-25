# 磁化率阈值处的二点衰减

目标见 [ENTRY](../ENTRY.md#磁化率阈值处的二点衰减)。Lean 放在 `ONModel3D/StatisticalMechanics/PhaseDiagram/Decay/`。数学依据是题源 `4730c9d` 的 `research/ising-to-o-n/work/` 和相图单元的 `work/xy/endpoint.md`。一般分量数的依赖分两页：[严格幂次](decay-strict.md)（$N=3,4$）和[红外尺度消失](decay-vanish.md)（$N\ge3$）。

各无限体积陈述都以 `Threshold.BoundaryState β ν` 为前提，即零磁化、纯、平移不变、内部不变且二点不可和的态。$\beta_*$ 处的 `isotropicState` 满足它（`Threshold.state_at_star`）。

## 进度

| 目标 | 范围 | 状态 |
| --- | --- | --- |
| XY 全温段 | $0<\beta\le\beta_c(2)$，所有格点 | 已证，`Planar.free_power_decay` |
| 红外尺度消失 | $N=2$ | 已证，`Planar.star_axial_decay` |
| 红外尺度消失 | $N\ge3$ | 汇总已证，`Combine.axial_decay_direct`。`Combine.Constant` 已归结为选择器的三条输出（`Far.Constant.constant`），`Combine.Inward` 已归结为一条平均矩（`Backward.Double.inward_of_average`）。反设下二荷相对幅度趋于零，所以 `Combine.Comparable` 等价于主定理，不是捷径，见[依赖页](decay-vanish.md) |
| 严格幂次与盒和 | $N=2$ | 已证，`Planar.star_power` |
| 严格幂次与盒和 | $N=3,4$ | 条件归约已证，`Result.strict_at_star`；唯一前提 `Deficit.HasDeficit`（快纪录的四阶亏损）有候选证明、待译，拆分见[四阶亏损](deficit.md) |

## XY 的论证

沿用 `endpoint.md` 到 (7) 的路线，改动一处：不构造谱函数 $H$，尺度 $j$ 上的累计亏损取 $2j-\log_2X_{2^j}$ 加一个有界修正，$X_R$ 是盒和，修正来自光滑窗的方差。

1. **平坦一步的极限**（`Decay/Flat`，任意 $N\ge2$）。沿亏损增量趋零的尺度列，按方差定标的场收敛到无质量高斯场，因为相邻两尺度的方差比取极值时，极限谱恰为反平方。所以四阶亏损大于 $\zeta$ 时，增量至少为 $\lambda(\zeta)>0$。
2. **二荷的增长。** 二荷盒和的纪录处四阶亏损有正下界，与第 1 条合并得 $Y_R\lesssim R^{1-2\tau}$，再得单臂一访 $A(v)\lesssim(1+|v|)^{-1-\tau}$。
3. **单臂的传递和计数。** 合格尺度之间一访相对振幅至多按尺度比下降，短步只损失常数，与第 2 条的上界合并，累计亏损线性增长。
4. 其余温度由 Ginibre 单调性得到。`planar_threshold` 把结论用到 $\beta_*(2)$。

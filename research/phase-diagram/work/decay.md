# 磁化率阈值处的二点衰减

目标见 [ENTRY](../ENTRY.md#磁化率阈值处的二点衰减)。Lean 放在 `ONModel3D/StatisticalMechanics/PhaseDiagram/Decay/`。数学依据是题源 `4730c9d` 的 `research/ising-to-o-n/work/` 和相图单元的 `work/xy/endpoint.md`。一般分量数的依赖分两页：[严格幂次](decay-strict.md)（$N=3,4$）和[红外尺度消失](decay-vanish.md)（$N\ge3$）。

各无限体积陈述都以 `Threshold.BoundaryState β ν` 为前提，即零磁化、纯、平移不变、内部不变且二点不可和的态。$\beta_*$ 处的 `isotropicState` 满足它（`Threshold.state_at_star`）。

## 进度

| 目标 | 范围 | 状态 |
| --- | --- | --- |
| XY 全温段 | $0<\beta\le\beta_c(2)$，所有格点 | 已证，`Planar.free_power_decay` |
| 红外尺度消失 | $N=2$ | 已证，`Planar.star_axial_decay` |
| 红外尺度消失 | $N\ge3$ | `Backward.Double.axial_decay_of_selected`。两条远腿的下界已接入，只待反设下的选择器输出 `Far.Selected`，见[依赖页](decay-vanish.md) |
| 严格幂次与盒和 | $N=2$ | 已证，`Planar.star_power` |
| 严格幂次与盒和 | $N=3,4$ | 条件归约已证，`Result.strict_at_star`；前提 `Deficit.HasDeficit` 已归结为 `Deficit.ColumnChange`（`has_deficit_of_change`），有候选证明、待译，见[四阶亏损](deficit.md) |

## 阈值处的接口

从 `7da6bd95` 接续，题源为 `4730c9da`。[Result.lean](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/Decay/Result.lean) 把两路输入都限制在 $\beta_*(N)$ 的各向同性态，只需一对不同的内部坐标。下面三条仍是条件定理，已核对完整类型和公理。

* `Result.strict_at_star_of_change` 对 $2\le N\le 4$ 同时给出轴向和盒和上界。$N=3,4$ 还需 `ColumnChange`。常数在选择半径和空间坐标轴之前取定。
* `Result.axial_at_star_of_change` 在这个范围由同一输入得到第一项，不用选择器。
* `Result.axial_at_star_of_selected` 对所有 $N\ge 2$ 给出第一项。$N\ge 3$ 时在反设 `Combine.Quadratic` 下只需 `Far.Selected`。`Far.Mixed.second` 已由同一输出证明，对每个 $C$ 都成立。$N=2$ 直接引用 `Planar`。

### 在途证明

* 选择器的二次型下界见 `Chain.reserve`，轴向下界和一般上界见 `Chain.pinch`。正性只用于无迹标记，`Selector.Fat.colour_ne_zero` 验证实际用词。`Chain.low` 已给出单点混色词估计。
* 四阶亏损沿用 `Layers.apart` 和 `Layers.side_small`，分别对应二进深度和格胞边长的上界。格胞、行核与消矩见 `Deficit/Mirror` 及 `Deficit/Fine/Offset`。薄层应用按 `slow/fine.md` (1) 与 `slow/stratum.md` (2) 取 $d_i\le W(R/W)^{-\epsilon}$。原 `FineLow` 缺少此限制，不能直接从这两式引用，未将它作为已证结论。
* `Selector.Hit.hit` 及 `Selector.Hit.tube` 已证，系数为 $N/2$。按题源 `405f1a36` 修订的 `Duration.cell_factorial` 给出逐序阶乘估计，`Selector.Fat.growth` 合计循环次序，`Selector.Law.Circles.mass_le` 合并正性与倒数权试验。`Selector.Kernel.exhausted_of_generated` 已把核取等归结为圈律及命中估计。尚需实现圈律，证明 `Chain.Colour` 并读出选择器的三项。
* `Deficit.Fine.zero` 已给出无报告累积量的高频算子界，尚需有真面的条件估计。镜像矩正在接固定层的 `Mirror.ComponentEstimate`，单个分拆的混合范数见 `Mirror.Block.Input.term_sum`。
* `Deficit.Joint.column_change` 保留参数次序，将 `ColumnChange` 归结为 `TerminalStart`、`Joint.Screened` 和 `Joint.Uniform`。筛选与共同上界须使用同一族试验，按阶有多项式个数。递进的存活步方程见 `Deficit/Ladder/Pair/Result`，费用界与内部停止条件仍在接入。

## XY 的论证

沿用 `endpoint.md` 到 (7) 的路线，改动一处：不构造谱函数 $H$，尺度 $j$ 上的累计亏损取 $2j-\log_2X_{2^j}$ 加一个有界修正，$X_R$ 是盒和，修正来自光滑窗的方差。

1. **平坦一步的极限**（`Decay/Flat`，任意 $N\ge2$）。沿亏损增量趋零的尺度列，按方差定标的场收敛到无质量高斯场，因为相邻两尺度的方差比取极值时，极限谱恰为反平方。所以四阶亏损大于 $\zeta$ 时，增量至少为 $\lambda(\zeta)>0$。
2. **二荷的增长。** 二荷盒和的纪录处四阶亏损有正下界，与第 1 条合并得 $Y_R\lesssim R^{1-2\tau}$，再得单臂一访 $A(v)\lesssim(1+|v|)^{-1-\tau}$。
3. **单臂的传递和计数。** 合格尺度之间一访相对振幅至多按尺度比下降，短步只损失常数，与第 2 条的上界合并，累计亏损线性增长。
4. 其余温度由 Ginibre 单调性得到。`planar_threshold` 把结论用到 $\beta_*(2)$。

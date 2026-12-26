# 磁化率阈值处的二点衰减

目标见 [ENTRY](../ENTRY.md#磁化率阈值处的二点衰减)。Lean 放在 `ONModel3D/StatisticalMechanics/PhaseDiagram/Decay/`。数学依据是题源 `4730c9d` 的 `research/ising-to-o-n/work/` 和相图单元的 `work/xy/endpoint.md`。一般分量数的依赖分两页：[严格幂次](decay-strict.md)（$N=3,4$）和[红外尺度消失](decay-vanish.md)（$N\ge3$）。

各无限体积陈述都以 `Threshold.BoundaryState β ν` 为前提，即零磁化、纯、平移不变、内部不变且二点不可和的态。$\beta_*$ 处的 `isotropicState` 满足它（`Threshold.state_at_star`）。

## 进度

| 目标 | 范围 | 状态 |
| --- | --- | --- |
| XY 全温段 | $0<\beta\le\beta_c(2)$，所有格点 | 已证，`Planar.free_power_decay` |
| 红外尺度消失 | $N=2$ | 已证，`Planar.star_axial_decay` |
| 红外尺度消失 | $N\ge3$ | 已证，`Result.axial_at_star`，并有任意边界态的 `Result.axial_of_boundary`，见[依赖页](decay-vanish.md) |
| 严格幂次与盒和 | $N=2$ | 已证，`Planar.star_power` |
| 严格幂次与盒和 | $N=3,4$ | 条件归约已证，`Result.strict_at_star`；前提 `Deficit.HasDeficit` 已归结为 `Deficit.ColumnChange`（`has_deficit_of_change`），正在接入联合停止，见[四阶亏损](deficit.md) |

## 阈值处的接口

从 `7da6bd95` 接续，题源为 `4730c9da`。[Result.lean](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/Decay/Result.lean) 汇总阈值处的结论。

**第一项已证**（`442d6a65`）。`Result.axial_at_star` 只取 $2\le N$ 和 $k\in\mathrm{Fin}\,3$，沿自然数的 `atTop` 取极限。已用题面同型的 Lean 声明确认量词，并核对证明项。公理只有 `propext`、`Classical.choice`、`Quot.sound`。$N=2$ 引用 `Planar.star_axial_decay`，$N\ge3$ 将 `Threshold.state_at_star` 代入 `Result.axial_of_boundary`。

* `Result.strict_at_star_of_change` 对 $2\le N\le 4$ 同时给出轴向和盒和上界。$N=3,4$ 还需 `ColumnChange`。常数在选择半径和空间坐标轴之前取定。
* `Result.axial_at_star_of_change` 在这个范围由同一输入得到第一项，不用选择器。
* `Result.axial_at_star_of_selected` 对所有 $N\ge 2$ 给出第一项。$N\ge 3$ 时在反设 `Combine.Quadratic` 下只需 `Far.Selected`。`Far.Mixed.second` 已由同一输出证明，对每个 $C$ 都成立。$N=2$ 直接引用 `Planar`。

### 证明进度

* 选择器的二次型下界见 `Chain.reserve`，轴向下界和一般上界见 `Chain.pinch`。正性只用于无迹标记，`Selector.Fat.colour_ne_zero` 验证实际用词。`Chain.low` 已给出单点混色词估计。
* 四阶亏损沿用 `Layers.apart` 和 `Layers.side_small`，分别对应二进深度和格胞边长的上界。格胞、行核与消矩见 `Deficit/Mirror` 及 `Deficit/Fine/Offset`。薄层应用按 `slow/fine.md` (1) 与 `slow/stratum.md` (2) 取 $d_i\le W(R/W)^{-\epsilon}$。原 `FineLow` 缺少此限制，不能直接从这两式引用，未将它作为已证结论。
* `Selector.Hit.hit` 及 `Selector.Hit.tube` 已证，系数为 $N/2$。按题源 `405f1a36` 修订的 `Duration.cell_factorial` 给出逐序阶乘估计，`Selector.Fat.growth` 合计循环次序，`Selector.Law.Circles.mass_le` 合并正性与倒数权试验。`Selector.Kernel.exhausted_of_generated` 已把核取等归结为圈律及命中估计。圈律见 `Selector.State.generated`，混色收缩见 `Chain.colour`。核取等给出 `Selector.exhausted`，三项输出已由 `Selector.selected` 合并。
* `Deficit.Fine.zero` 已给出无报告累积量的高频算子界。真面条件估计已接到 `Fine.Past.fine_point`（`5640e079`）及 `Fine.Thin.fine_layer`（`6bbf830c`），分别给出逐点取矩后求平方和的全盒界和单槽的薄层界。`Subspace.projection`（`b3c07cde`）构造每个奇偶格胞上的多项式投影和相应正交基。
* 镜像矩的逐块位置求和见 `Mirror.Block.Input.term_sum`，有号位移见 `Mirror.Estimate.fixed_record`。孤立标签较少时，`Mirror.Weak.estimate`（`f34f41d6`）已将二维秩计数与跨簇更新合并，见[镜像矩](deficit-mirror.md#l11-的形式化)。`Subspace.result`（`f92b167c`）将终止子空间估计归结为两条细格估计与 `MirrorMoment`，法向平移见 `Terminal.translation`（`016532f8`）。
* 实际收口用 `Deficit.Joint.Finish.column_change`（`60142dfd`）。`Terminal.start` 按镜面和阶数合并初始试验，`Joint.Control.screened` 需同一族静态试验在原阶及低阶子表上的上界。`Joint.Last.current` 已覆盖一张面上最后一轮的首个失败点，见[末步与末轮](deficit.md#远端行的离散形式)。

## XY 的论证

沿用 `endpoint.md` 到 (7) 的路线，改动一处：不构造谱函数 $H$，尺度 $j$ 上的累计亏损取 $2j-\log_2X_{2^j}$ 加一个有界修正，$X_R$ 是盒和，修正来自光滑窗的方差。

1. **平坦一步的极限**（`Decay/Flat`，任意 $N\ge2$）。沿亏损增量趋零的尺度列，按方差定标的场收敛到无质量高斯场，因为相邻两尺度的方差比取极值时，极限谱恰为反平方。所以四阶亏损大于 $\zeta$ 时，增量至少为 $\lambda(\zeta)>0$。
2. **二荷的增长。** 二荷盒和的纪录处四阶亏损有正下界，与第 1 条合并得 $Y_R\lesssim R^{1-2\tau}$，再得单臂一访 $A(v)\lesssim(1+|v|)^{-1-\tau}$。
3. **单臂的传递和计数。** 合格尺度之间一访相对振幅至多按尺度比下降，短步只损失常数，与第 2 条的上界合并，累计亏损线性增长。
4. 其余温度由 Ginibre 单调性得到。`planar_threshold` 把结论用到 $\beta_*(2)$。

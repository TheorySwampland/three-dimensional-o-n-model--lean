# 磁化率发散集合上的估计

[目标与次序](../ENTRY.md#磁化率发散集合上的估计)和[题源](../input/README.md#divergent-susceptibility)固定了四条声明。Lean 目录为 [Susceptibility](../../../ONModel3D/StatisticalMechanics/Susceptibility/)，声明前缀为 `QFTModel.ONModel3D.StatisticalMechanics.Susceptibility`。定义按题面 `54bf7118` 接入，前两条沿用 `d7900fd1` 的量词。第四条以统一对数界为准。

## 轴值与盒和

取 $G$ 为全点积二点，$X_R$ 为半径 $R$ 的闭立方盒和，含原点。自有稿 `cdbd3115` 中 `response/annulus.md` 的式 (1) 是这里要证的结论。发散集合可能不连通，证明对每个给定的逆温度单独进行。

* `Common` 将题面的二点、盒和和发散条件接到相图库。零磁化时，发散条件给出 `Threshold.BoundaryState` 的全部假设。
* `Easy.bound` 已覆盖 $N=2$ 或自发磁化非零的情形。前者用已经形式化的严格幂次、镜面下界和自由态单调性。后者在遍历最大化态上用聚类，再用平移不变 Gibbs 态的点积二点相同。三个轴共用常数。
* 其余情形取 $s=8X_R$，以 $T$ 记齐次正场下的单轴横向二点，选择场强使 $\sum T=s$。`Kernel.Limit` 给出偶周期盒在固定正场下的带权收敛。`Torus` 把原场和垂直探测场放在同一个有限图上，并以单点重采样得到与盒宽无关的对角下界。
* `Response.bound` 给出角响应的三项上界。`Mark` 用球面旋转和 Lee–Yang 界处理两处标记，`Path` 给出角梯度、端点和访问数的共同正权展开。`Window` 在每条路径上扣除常数，`Turn` 以反射正性控制远项。`Scale` 在 $s^{24/25}\le n\le s^{49/50}$ 选择短时间窗。
* 写 $w=s/\sqrt{\log s}$。`Bulk.moment` 按 `disorder/slice.md` 得到 $\sum |x|_\infty^2 T(x)\lesssim s w^2$。这里用周期实距离作转角，按所有起点平移后，位移的平方由转角差平方的平均控制。$N=3,4$ 再用 $T\le G/N$。
* $N\ge5$ 用 `disorder/gap.md` 的弱场带。`Weak` 固定 $4w\le a\le s$，只读 $8a\le|x_1|<16a$ 的质量。取周期 $64a$，把转角从零增加到 $w$ 的区间放在距零层 $16a$ 处。在所读位移上，至少 $1/32$ 的起点能让两端同时处在强场区且转角差恰为 $w$。用 `Probe` 的两项误差，所得质量至多 $Cs(w/a)^4$。固定 $s,a$ 先送周期盒趋于无穷。`Tail.cubic` 按二进尺度求和，再在 $s/2$ 附近取切面，吸收剩余三阶矩。这样 `Annulus.bound` 所需的权只到三次。盒外用轴比界和带权 Cauchy–Schwarz，盒内用 $s=8X_R$，再接 `Kernel.overlap` 的两背景比较。

`Average.bound` 已完成所需的有限图加权亏损界，指数为 $16/5$。在正交背景上按半径条件化，共用角图的正荷估计、逐点削弱界与反向路径求和。`Mass.of_average` 在有限图积分磁化率负幂的导数，再用零场发散和正场极限，得到 $1\le C h^2 s^{11/3}$。`Probe.of_average` 从同一有限图界得到弱场带所需的平方根及平方误差。

**第一条已证**。提交 `24b07b5f`，导入 [Axial](../../../ONModel3D/StatisticalMechanics/Susceptibility/Axial.lean)，使用 `axial_product_lower_bound`。按 `d7900fd1` 原完整类型另作实例核验。224 个模块均经原生增量检查，1427 个公开声明已核对类型与公理，最终证明项只用 `propext`、`Classical.choice`、`Quot.sound`。这里没有加入发散集的连通性假设，也没有声称内环带版本。

## 增压与对偶能量

第二条及第四条共用压强与对偶能量。按 `eec247ec` 的 `neutrality/tile.md` 先做增压估计，再推出第二条的两组部分和界。固定宽度先取时间极限，原有 `FixedCenter.Large.prismGain` 的归一化比题面多 $2/\mu^2$。

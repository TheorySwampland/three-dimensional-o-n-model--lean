# 磁化率发散集合上的估计

[目标与次序](../ENTRY.md#磁化率发散集合上的估计)和[题源](../input/README.md#divergent-susceptibility)固定了四条声明。Lean 目录为 [Susceptibility](../../../ONModel3D/StatisticalMechanics/Susceptibility/)，声明前缀为 `QFTModel.ONModel3D.StatisticalMechanics.Susceptibility`。定义按题面 `54bf7118` 接入，前两条沿用 `d7900fd1` 的量词。第四条以统一对数界为准。

## 轴值与盒和

取 $G$ 为全点积二点，$X_R$ 为半径 $R$ 的闭立方盒和，含原点。自有稿 `cdbd3115` 中 `response/annulus.md` 的式 (1) 是这里要证的结论。发散集合可能不连通，证明对每个给定的逆温度单独进行。

* `Common` 将题面的二点、盒和和发散条件接到相图库。零磁化时，发散条件给出 `Threshold.BoundaryState` 的全部假设。
* `Easy.bound` 已覆盖 $N=2$ 或自发磁化非零的情形。前者用已经形式化的严格幂次、镜面下界和自由态单调性。后者在遍历最大化态上用聚类，再用平移不变 Gibbs 态的点积二点相同。三个轴共用常数。
* 其余情形取 $s=8X_R$，以 $T$ 记齐次正场下的单轴横向二点，选择场强使 $\sum T=s$。`Kernel.Limit` 给出偶周期盒在固定正场下的带权收敛。`Torus` 把原场和垂直探测场放在同一个有限图上，并以单点重采样得到与盒宽无关的对角下界。
* 还需完成逐路的时间窗抵消、弱场估计和取极限。按 `disorder/slice.md` 控制 $T$ 的二阶矩。$N=3,4$ 可用 $T\le G/N$，$N\ge5$ 则按 `disorder/gap.md` 在转角带内减小探测场，结合 `disorder/overlap.md` 的几何平均估计。此处只需控制带三次多项式权的尾部。

其余三条待接。核验只做原生增量检查，公开声明按批核对类型和公理。

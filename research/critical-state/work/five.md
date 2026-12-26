# 五个正交平面的固定中心

按[题面](../input/README.md#five-orthogonal-planes)证明 $N\ge10$ 的两条自由盒结论。温度条件取 $\beta>0$ 且 $m_*(\beta)=0$，第二条使用临界点的已证消失。保留[六平面证明](moderate.md)及其适用范围。代码在 [FixedCenter/Five](../../../ONModel3D/StatisticalMechanics/FixedCenter/Five/)。

## 依据

用题源 [centerstep](https://github.com/TheorySwampland/three-dimensional-o-n-model/tree/a1e1c086212e65f56a64230df8893e825b07c0ee/research/phase-diagram/work/centerstep) 的五平面递推及输运、热流、副本和角增压比较。一次和二次费用的衔接用同组 [axis](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/6aeb462aab02ac829b7d265e10ec381713dda06c/research/phase-diagram/work/centerstep/axis.md) 与 [rate](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/6aeb462aab02ac829b7d265e10ec381713dda06c/research/phase-diagram/work/centerstep/rate.md)。

易平面只取 $Q=567/25>68/3$，从而 $r=Q/(Q-4)=567/467$。一次和二次费用分别以 $A=0.3527$、$B=0.4476$ 为目标，平均指数为 $0.40015$。五平面比较留到 $0.40005$。有限体积先送柱高，再送横截面。最终由已有的自由柱估计和半步采样返回普通自由立方盒。

## 证明

* [Closure](../../../ONModel3D/StatisticalMechanics/FixedCenter/Five/Closure/Result.lean) 已从五平面比较推出原有的递推条件并接入固定中心结论。换尺度指数取 $0.20001$，大于递推系数的上界，且其两倍严格小于 $0.40005$。
* [Exchange](../../../ONModel3D/StatisticalMechanics/FixedCenter/Five/Exchange/Result.lean) 已将该比较归结到两对互不相交坐标的单次角增压转移。只在少量需替换的位置支付逐点费用。
* [Pressure](../../../ONModel3D/StatisticalMechanics/FixedCenter/Five/Pressure/Result.lean) 已证上述 $r$ 的易平面增压界。[Harmonic](../../../ONModel3D/StatisticalMechanics/FixedCenter/Five/Harmonic/Result.lean) 给出平面差及四次谐波的增压界。[Axis](../../../ONModel3D/StatisticalMechanics/FixedCenter/Five/Axis/Result.lean) 以对偶测试控制四轴旋转的四次费用。
* [Path](../../../ONModel3D/StatisticalMechanics/FixedCenter/Five/Path/Result.lean) 将一次、平移起点的二次和旋转的四次费用用同一个条件表的对偶势连接。[Outer](../../../ONModel3D/StatisticalMechanics/FixedCenter/Five/Outer/Rate.lean) 对共同外部资料积分后得到 $t^{0.3527}$ 和 $t^{0.4476}$ 的界。[Prism](../../../ONModel3D/StatisticalMechanics/FixedCenter/Five/Prism/Uniform.lean) 用已有拼砌估计在所有平面对上同时选取常数。
* [Transport](../../../ONModel3D/StatisticalMechanics/FixedCenter/Five/Transport/Order.lean) 证明光滑费用下最优输运的保序性。[Posterior](../../../ONModel3D/StatisticalMechanics/FixedCenter/Five/Posterior/Box.lean) 用紧逼近处理一般凸费用。[Moment](../../../ONModel3D/StatisticalMechanics/FixedCenter/Five/Moment/Result.lean) 用四轴半径的投影分布及两张角配分的截断级数估计小半径费用。[Charge](../../../ONModel3D/StatisticalMechanics/FixedCenter/Five/Charge/Result.lean) 将斜率比较写成左、右各自可以积分的代价，保留阶数取 $1.9999$。
* [Heat](../../../ONModel3D/StatisticalMechanics/FixedCenter/Five/Heat/Result.lean) 控制各噪声尺度的预测损失，[Differential](../../../ONModel3D/StatisticalMechanics/FixedCenter/Five/Differential/Result.lean) 控制例外位置。[Prepare](../../../ONModel3D/StatisticalMechanics/FixedCenter/Five/Prepare/Result.lean) 把这些估计与插值熵、速度和端点费用合并。坐标截断取 $b=t^{0.023725}$，速度截断取 $h=t^{0.023735}$。
* [Experiment](../../../ONModel3D/StatisticalMechanics/FixedCenter/Five/Experiment/Result.lean) 在每个内插位置比较第一份表和噪声副本。对所有例外集的带罚角配分取最大，可以直接在参考律上检验指数矩。正反两次坐标换元中共同的一阶项相消。[Passage](../../../ONModel3D/StatisticalMechanics/FixedCenter/Five/Passage/Result.lean) 先在固定位置将各相邻尺度的差累加到预测的最大值，再对 $[t,1-t]$ 积分。截去的两端仅付每点 $O(t)$，避免在端点对内插熵乘以无界的倒数。
* [Assembly](../../../ONModel3D/StatisticalMechanics/FixedCenter/Five/Assembly/Result.lean) 在每个给定的外部半径表上选择一份计划，只对显式费用作外层积分。用对数截断 $K=\lceil4|\log t|\rceil+1$ 和每组 $\lceil t^{-0.00001}\rceil$ 个副本，[Expense](../../../ONModel3D/StatisticalMechanics/FixedCenter/Five/Expense/Result.lean) 将内插、观测和例外项统一控制在每点 $O(t^{0.40005})$。这就满足五平面的换尺度要求。

## 交付

`7de486df` 的 [Result](../../../ONModel3D/StatisticalMechanics/FixedCenter/Five/Result.lean) 在 `QFTModel.ONModel3D.StatisticalMechanics.FixedCenter` 中给出两条原声明。

* `free_of_zero_of_five_planes` 对 $N\ge10$、$\beta>0$、$m_*(\beta)=0$ 给出 `IsFreeBoundaryState β (isotropicState N β)`。
* `exists_unique_critical_free_state_of_five_planes` 在 `criticalBeta N` 应用已证的零磁化及自由盒极限唯一性。

已分批检查 503 个新增模块及 3082 项声明。两条题面的全类型、证明项和公理均已核对，另对 $N=10,11$ 各核两条，公理仅有 `propext`、`Classical.choice`、`Quot.sound`。主定理和中间结果均由仓内增量原生检查通过。第一题的开放范围为 $5\le N\le9$。任意外界的 Gibbs 态唯一性仍单列。

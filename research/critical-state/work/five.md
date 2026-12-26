# 五个正交平面的固定中心

按[题面](../input/README.md#five-orthogonal-planes)证明 $N\ge10$ 的两条自由盒结论。温度条件取 $\beta>0$ 且 $m_*(\beta)=0$，第二条使用临界点的已证消失。保留[六平面证明](moderate.md)及其适用范围。代码在 [FixedCenter/Five](../../../ONModel3D/StatisticalMechanics/FixedCenter/Five/)。

## 依据

用题源 [centerstep](https://github.com/TheorySwampland/three-dimensional-o-n-model/tree/a1e1c086212e65f56a64230df8893e825b07c0ee/research/phase-diagram/work/centerstep) 的五平面递推及输运、热流、副本和角增压比较。一次和二次费用的衔接用同组 [axis](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/6aeb462aab02ac829b7d265e10ec381713dda06c/research/phase-diagram/work/centerstep/axis.md) 与 [rate](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/6aeb462aab02ac829b7d265e10ec381713dda06c/research/phase-diagram/work/centerstep/rate.md)。

易平面只取 $Q=567/25>68/3$，从而 $r=Q/(Q-4)=567/467$。一次和二次费用分别以 $A=0.3527$、$B=0.4476$ 为目标，平均指数为 $0.40015$。五平面比较留到 $0.40005$。有限体积先送柱高，再送横截面。最终由已有的自由柱估计和半步采样返回普通自由立方盒。

## 进度

* [Closure](../../../ONModel3D/StatisticalMechanics/FixedCenter/Five/Closure/Result.lean) 已从五平面比较推出原有的递推条件并接入固定中心结论。换尺度指数取 $0.20001$，大于递推系数的上界，且其两倍严格小于 $0.40005$。
* [Exchange](../../../ONModel3D/StatisticalMechanics/FixedCenter/Five/Exchange/Result.lean) 已将该比较归结到两对互不相交坐标的单次角增压转移。只在少量需替换的位置支付逐点费用。
* [Pressure](../../../ONModel3D/StatisticalMechanics/FixedCenter/Five/Pressure/Result.lean) 已证上述 $r$ 的易平面增压界。[Harmonic](../../../ONModel3D/StatisticalMechanics/FixedCenter/Five/Harmonic/Result.lean) 给出平面差及四次谐波的增压界。[Axis](../../../ONModel3D/StatisticalMechanics/FixedCenter/Five/Axis/Result.lean) 以对偶测试控制四轴旋转的四次费用。
* 正在接合给定四轴外资料的保序输运、角配分斜率、热流及位置例外估计。两条完整声明仍待核验。上述条件归约本身不扩大已证维数范围。

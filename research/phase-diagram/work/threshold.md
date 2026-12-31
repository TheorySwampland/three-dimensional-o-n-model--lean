# 三维 XY 的磁化率阈值

本项只处理 `QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.xy_thresholds`。源码在 [Susceptibility/Threshold](../../../ONModel3D/StatisticalMechanics/Susceptibility/Threshold/)，下文的定理名均相对于该命名空间。题面版本为 `28ff4356695d6bb923dbeff39b7486c4e8524092`，数学依据为研究稿 `ae40fc257cee47b93164336fe5fec9f78ebce6b9` 的 H208 及所引结果。

## 已核验的结论

* `7fb482adf` 的 [Reduction](../../../ONModel3D/StatisticalMechanics/Susceptibility/Threshold/Reduction.lean) 在取下确界之前比较两个集合。`free_eq` 对完整自由立方盒极限使用 `free_unique`，保留 $0\le\beta$。`PhaseDiagram.Threshold.summable_zero` 排除零点。`stationary_eq` 用 `Common.divergence_iff` 处理正逆温度上存在平移不变 Gibbs 态的量词。两集合都等于 $[\beta_\chi,\infty)$。发散而磁化为零的集合恰为 $[\beta_\chi,\beta_c]$。`xy_thresholds_iff` 用 `phase_diagram_two` 和 `ordered_two_iff` 将完整题面等价地化为 $\beta_c\le\beta_\chi$。
* `e75ed1525` 的 [Band/Contact](../../../ONModel3D/StatisticalMechanics/Susceptibility/Threshold/Band/Contact.lean) 对闭区间内任意给定温度的真实自由态给出一、二荷相对增长、四阶亏损和两点严格上下幂。常数可随温度变化。只有 [Band/Lower](../../../ONModel3D/StatisticalMechanics/Susceptibility/Threshold/Band/Lower.lean) 中跨温度使用的绝对下界直接从点态单调性传递。
* `e49d6c278` 将 [Rigid/Growth](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Rigid/Growth.lean) 中旧的私有比较名改为 `0c2adbd24` 公开的 `Law.reciprocal_comparison`。原调用在旧缓存中已通过，重放源码会报找不到标识符。修复只改变调用名。
* `c60be90da` 的 [Synchronous](../../../ONModel3D/StatisticalMechanics/Susceptibility/Threshold/Synchronous/) 用同步正核得到 `determinant_sq`。估计 `window_even` 逐次消去磁腿，允许重复位置。`second_le` 控制的是整个窗的二次项。
* `4f76f63ea`、`4e2f8fd2c`、`c31bb1649` 处理 H198 的热响应。先保留任意有限个真实键，积分后取上确界。`Response.exists_regular` 为一族可数测试共同选温。给测试加正常数以控制对数时，协方差不变。[Enhance/Result](../../../ONModel3D/StatisticalMechanics/Susceptibility/Threshold/Enhance/Result.lean) 用局部增键的正项展开及 Hölder 不等式控制任意固定中性角表。比较允许使用同一有限键组的全部平移，常数与平移位置无关。[Response/Field/Result](../../../ONModel3D/StatisticalMechanics/Susceptibility/Threshold/Response/Field/Result.lean) 从整盒非负和推出对每个紧支磁测试的任意固定次幂，关联为 $o(R^{-\rho})$，其中 $\rho<3$，$R=2^n$。

## 同温度重放

[Band/Parameter](../../../ONModel3D/StatisticalMechanics/Susceptibility/Threshold/Band/Parameter.lean) 把 $b\in[\beta_\chi,\beta_c]$ 作为参数，分别证明数值界和 `BoundaryState`。[Replay/Kernel](../../../ONModel3D/StatisticalMechanics/Susceptibility/Threshold/Replay/Kernel.lean) 从指定结论读取证明项，只为依赖端点的定义、结构和证明增加参数。每份新声明通过 Lean 的 `addDecl` 交给内核检查。所需证明体由调用模块的显式 `import all` 列出。原定理及其类型均保留。

原长度证明用辅助区间 $[\beta_\chi/2,\beta_\chi]$。在本题的固定温度取 $[b,b]$。零质量窗上的三处端点识别直接由两条区间不等式推出，序列极限由常值列给出。因而没有使用 $b$ 下方所有温度的磁化率可和性。反射公式中真实的半键系数仍取 $b/2$。

## 核验和接续

冻结的五份文件通过 SHA-256 校验。解答仓的四份定义与冻结版仅有导入路径前缀的差别。检查时只导入解答模块。单文件按导入顺序运行 `.lake/dc/check <文件.lean>`，临时核对用 `.lake/dc/check --stdin`。第一批归约与闭温带八模块合计 4,754 个常量、4,096 个定理，热响应与同步窗四十模块合计 447 个常量、360 个定理，已核对证明体、实际来源与传递公理，只有 `propext`、`Classical.choice` 和 `Quot.sound`。

接下来要将选温、整球外预测、主场上的首标量、内外两端的共同子列、远端作用与方向差接在同一份原格数据上。最终目标仍须证明反向不等式。任何仅在原端点、给定规则温度或给定极限读数下的结论都不能单独代替它。

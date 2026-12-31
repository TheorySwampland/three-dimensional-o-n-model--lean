# 三维 XY 的磁化率阈值

[Result](../../../ONModel3D/StatisticalMechanics/Susceptibility/Threshold/Result.lean) 的 `QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.xy_thresholds` 已无条件证明。对三维两分量模型，$0<\beta_c$，自由态与平移不变 Gibbs 态的磁化率发散集的下确界都等于 $\beta_c$。对每个 $\beta>0$，自发磁化为正当且仅当 $\beta_c<\beta$。

题面取自 `28ff4356695d6bb923dbeff39b7486c4e8524092`，证明从研究稿 `ae40fc257cee47b93164336fe5fec9f78ebce6b9` 的 H208 及其依赖倒推。下文模块名相对于 [Susceptibility/Threshold](../../../ONModel3D/StatisticalMechanics/Susceptibility/Threshold/)。本次只处理两分量命题。

## 反向不等式

* `7fb482adf` 的 [Reduction](../../../ONModel3D/StatisticalMechanics/Susceptibility/Threshold/Reduction.lean) 在取下确界前识别发散集。自由态的定义保留 $0\le\beta$。用自由立方盒极限的唯一性识别自由态，零点由独立自旋的可和性排除。正逆温度下 `Common.divergence_iff` 处理平移不变 Gibbs 态的存在量词。两集合均为 $[\beta_\chi,\infty)$，发散而磁化为零的温度恰为 $[\beta_\chi,\beta_c]$。
* `ea4a1c098` 的 `critical_le_betaChi` 排除 $\beta_\chi<\beta_c$。若开区间非空，[Response/Regularize](../../../ONModel3D/StatisticalMechanics/Susceptibility/Threshold/Response/Regularize.lean) 的 `exists_regular` 在其中为所有盒测试共同选出一个规则温度。该点属于前述闭区间。[Band/Exclusion](../../../ONModel3D/StatisticalMechanics/Susceptibility/Threshold/Band/Exclusion.lean) 的 `no_regular` 在该点用 `Small.density` 给出的下界推出矛盾。`xy_thresholds_iff` 随即用已有的正性、正磁化温区和另一方向的不等式恢复完整题面。

## 同一温度上的证明

* **选取峰值**　H198 的热响应先保留有限个真实键再积分。测试的常数偏移使对数估计适用，且保持协方差。[Enhance/Result](../../../ONModel3D/StatisticalMechanics/Susceptibility/Threshold/Enhance/Result.lean) 用正项展开和 Hölder 不等式，将中性余弦与固定的有限键组比较。H191 的外部非零读数与盒测试上界给出 `Density.cosine_bound`。用 $D_\nu(X,r)$ 表示 $X$ 在球外观测量闭包上的 $L^2(\nu)$ 正交投影范数。规则性使每个固定的 `Orbit.window` 都满足衰减估计。具体地，$D_\nu(X,R)$ 在任意 $0<\rho<3$ 时有 $O(R^{-\rho})$ 界，常数可以依赖该窗。另一方面，主场极限有维数 $1\le d<11/4$ 的可见首标量。先固定二进尺度，再令格距趋零，得到 `Orbit.window_lower`。[Projection/Maximum](../../../ONModel3D/StatisticalMechanics/Susceptibility/Threshold/Projection/Maximum.lean) 对支撑在半径 $s_i$ 的立方盒中的窗 $X_i$，在每一行取 $2^{\rho j}D_\nu(X_i,2^j s_i)$ 关于 $j$ 的最大值，记最大值点为 $n_i$。
* **共同子列**　[Assembly/Exclusion](../../../ONModel3D/StatisticalMechanics/Susceptibility/Threshold/Assembly/Exclusion.lean) 固定 $11/4<45/16<23/8<47/16<95/32$，三个中间指数依次用于外端参考、峰值、内端历史。H199 和 H203 在峰值序列上选内端深度和外端终层 $J_i$。`Assembly.select_far` 在保留内端极限的同时实现外端主场。[Assembly/Inner](../../../ONModel3D/StatisticalMechanics/Susceptibility/Threshold/Assembly/Inner.lean) 用反例子列传递迭代极限。不同端点的主场可以不同，无需假设全格距极限唯一。
* **远端观测量**　H192 在选定主场上识别各半径的首标量。H202 至 H205 将外部投影矩估计和有符号标量的余项界落实到原格。在峰值半径 $N_i=2^{n_i}s_i$ 上，磁网格指标为 $4N_i$，终层指标为 $4\cdot2^{J_i}N_i$。[Assembly/Frame](../../../ONModel3D/StatisticalMechanics/Susceptibility/Threshold/Assembly/Frame.lean) 用同一参考窗和终层读数的实际协方差作分母。`Contradiction.prepare` 得到同一列上的校准、漂移与远端估计。
* **方向差**　分别记磁偶极的期望和远端归一化协方差为 $m,\ell$，插入标量后相应的读数为 $f,h$。H206 的同步平方估计与分离极限给出 $mh=\ell f$、非对角的 $m>0$ 和 $\ell/m$ 在对角附近趋零。这里的同盒预测估计直接给出所需极限，不要求额外的幂次速率。H207 固定标量插入点，沿坐标方向移动第一条磁腿。[Vector/Trajectory](../../../ONModel3D/StatisticalMechanics/Susceptibility/Threshold/Vector/Trajectory.lean) 对磁场维数 $\Delta>0$ 和正系数 $c_0$ 给出 $c_1=(2\Delta-d)c_0/(2\Delta)<c_0$。[Direction/Fixed](../../../ONModel3D/StatisticalMechanics/Susceptibility/Threshold/Direction/Fixed.lean) 对 $h=(\ell/m)f$ 取中心差，两个系数不同迫使 $\ell/m$ 的各方向导数为零。去掉一点的三维空间连通，故该比值恒为零，与远端校准的非零读数矛盾。`35ed33efd` 在原端点完成这一步。

## 闭温带重放

[Band/Parameter](../../../ONModel3D/StatisticalMechanics/Susceptibility/Threshold/Band/Parameter.lean) 为每个 $b\in[\beta_\chi,\beta_c]$ 证明正性、数值界和自由态的 `BoundaryState`。[Replay/Kernel](../../../ONModel3D/StatisticalMechanics/Susceptibility/Threshold/Replay/Kernel.lean) 读取指定结论的证明项，给依赖端点的定义、结构和证明增加温度参数。调用模块用 `import all` 明列所需的上游证明体。新声明位于 `Shift`，逐件由 Lean 的 `addDecl` 交给内核核查。整个区间内各点分别取常数。

* `e75ed1525`、`ff8596baa` 得到同温度的接触估计、两种磁荷的幂界和可见谱。原长度证明的辅助区间 $[\beta_\chi/2,\beta_\chi]$ 在此取为 $[b,b]$。需要识别端点时直接用两条区间不等式，序列极限由常值列给出。[Band/Scalar/Average](../../../ONModel3D/StatisticalMechanics/Susceptibility/Threshold/Band/Scalar/Average.lean) 从引入局部变量前的区间条件恢复常值列的证明。这一步无需假定所有小于 $b$ 的逆温度都有有限磁化率。
* `6c5f8efe7`、`fe20df590`、`d738240ce` 在同一温度重建平面、角度取样和轨道主场判据。反射中每条边计入两侧，能量公式仍用实际的 $b/2$。[Replay/Slab](../../../ONModel3D/StatisticalMechanics/Susceptibility/Threshold/Replay/Slab.lean) 保留这一系数。
* `3d9355cba`、`03371cd0d` 完成内外端及磁性方向估计的推广。在最终证明中，闭温带上的 `no_regular` 直接接受选温定理给出的规则性。
* 既有源码只改 [Rigid/Growth](../../../ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Equator/Rigid/Growth.lean) 的一处失效调用。`e49d6c278` 使用 `0c2adbd24` 已公开的 `Law.reciprocal_comparison`，原导入和引理类型均保留。

## 核验

五份冻结文件均通过清单中的 SHA-256 校验。解答仓的四份定义只在导入路径前缀上有差异。在独立命名空间重建冻结定义后，41 组定义相等由 `rfl` 通过，含相结构及投影共 49 条签名逐一相符。将原题面在两套定义下各作一次 `example`，均由 `xy_thresholds` 直接通过。核验不导入题面模块。

本次结果的静态导入闭包有 24,281 个本仓模块，无环，不含 `Challenge` 或未提交的 XY CFT 遗稿。逐个对照源码与编译产物，本仓导入清单全部相符。从主定理沿类型和证明项递归追溯，按常量名去重后覆盖本仓 134,825 个声明，其中 110,838 个定理。未发现占位证明或未解析的本仓引用。目标及 `critical_le_betaChi`、`Band.no_regular` 的传递公理均只有 `propext`、`Classical.choice` 和 `Quot.sound`。

新增的 437 个 Lean 模块全部在最终闭包内。逐件读出编译产物，按名称去重后有 22,547 个常量，其中 18,900 个定理。从目标的类型和证明项在这些模块内追溯，实际到达 21,032 个声明，含 18,075 个证明。编译器生成的五个递归实现都不在这条依赖链中。用 `Lean.Kernel.Environment.replay` 在初始环境不含待验模块的条件下分批重放，检查构造器、递归原理和证明体。`Smooth.Wall` 与 `Smooth.Difference` 各自为同一个方程引理生成了引用不同私有辅助项的证明，已在各自的导入环境下分别重放。

复编 `Growth` 的八个既有直接下游，产物与原缓存逐字节一致。另有七个既有模块的缓存早于源码。复编后其中两个的产物逐字节一致，其余五个模块的 84 条声明全部相同。

## 本地复核

核验使用 `lean-toolchain` 指定的 Lean 4.37.0-rc1。在仓根按导入顺序逐件运行 `.lake/dc/check <文件.lean>`。已有编译产物时，以下命令会展示主定理、反向不等式、闭温带排除引理的证明和主定理的传递公理。

```sh
.lake/dc/check --stdin <<'LEAN'
module
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Result
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Band.Exclusion

open QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold

#check @xy_thresholds
#print xy_thresholds
#print critical_le_betaChi
#print Band.no_regular
#print axioms xy_thresholds
LEAN
```

以下命令不导入 `Result`。它只导入该文件的上游和 Lean 工具，从已编译的模块中取回两条定理的证明体，在独立内核环境中重建它们。

```sh
.lake/dc/check --stdin <<'LEAN'
module
import Lean
meta import Lean.Replay
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Reduction
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Band.Exclusion

open Lean

run_cmd do
  let n := `QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.xy_thresholds
  let env := (← getEnv).toKernelEnv
  if (env.find? n).isSome then throwError "Goal already present"
  let p := ".lake/build/lib/lean/ONModel3D/StatisticalMechanics/Susceptibility/Threshold/Result.olean"
  let parts ← readModuleDataParts #[p, p ++ ".server", p ++ ".private"]
  let some (d, _) := parts.back? | throwError "Missing module data"
  let mut cs : Std.HashMap Name ConstantInfo := {}
  for c in d.constants do
    unless c.isTheorem do throwError "Expected a theorem at {c.name}"
    let some v := c.value? (allowOpaque := true) | throwError "Missing proof"
    if v.hasSorry then throwError "Incomplete proof"
    cs := Std.HashMap.insert cs c.name c
  let out ← Lean.Kernel.Environment.replay cs env
  let some (.thmInfo _) := out.find? n | throwError "Missing theorem"
  logInfo m!"Kernel replayed {n}"
LEAN
```

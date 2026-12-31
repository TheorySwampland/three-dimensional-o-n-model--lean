# 三维 O(N) 模型的 Gibbs 态唯一性

[Result](../../../ONModel3D/StatisticalMechanics/Susceptibility/ShortArm/Result.lean) 在 `090b7fc2b` 完成两条题面。固定 $N\ge2$ 和 $\beta>0$。以下定理名省略前缀 `QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm`。

| 定理 | 假设与结论 |
| --- | --- |
| [unique_of_summable](../../../ONModel3D/StatisticalMechanics/Susceptibility/ShortArm/Result.lean#L17) | 若 $\beta\notin\mathcal D_N$，则存在唯一的零场 Gibbs 态 $\nu$，且同一 $\nu$ 满足 [UniformLimit](../../../ONModel3D/StatisticalMechanics/Susceptibility/ShortArm/Definition.lean)。给定有限窗、连续测试和正误差后，同一个半径下限适用于所有外自旋。 |
| [unique_in_field](../../../ONModel3D/StatisticalMechanics/Susceptibility/ShortArm/Result.lean#L28) | 对每个单位方向 $e$ 和每个 $h>0$，存在唯一的 `ExternalField.IsFieldGibbs β e h` 概率律。场项是 $h\sum_i\langle e,s_i\rangle$，不要求磁化率有限。 |

两题均允许竞争态不具平移不变性。发散集的定义使用平移不变态，态的识别只要求参考态平移不变。证明按[题源](../input/README.md#boundary-screening)所指的 `cb35bb9f` 研究稿，从 `response/summable.md` 和 `response/reach.md` 倒推。下文路径相对于 [ShortArm](../../../ONModel3D/StatisticalMechanics/Susceptibility/ShortArm/)。

## 两种参考图

取不同坐标 $a,j$，写 $X_i=s_i^a$、$Y_i=s_i^j$，齐次场沿 $j$，令 $T(x,y)=\mathbb E(X_xX_y)$。先固定观察盒，再取足够大的真实偶周期。两条证明在 [screen](../../../ONModel3D/StatisticalMechanics/Susceptibility/ShortArm/Screen.lean) 共用同一边界估计。

* **零场**　[Reference.Zero.dot](../../../ONModel3D/StatisticalMechanics/Susceptibility/ShortArm/Reference/Zero/Cut.lean) 把发散集定义用于各向同性平移不变态，得到其点积二点函数可和。`stable_cut` 给出一层严格收缩的切面，周期极限把收缩系数传到充分大的环面。逐块迭代后，`Reference.Zero.decay` 给出 $T(x,y)\le C e^{-c|x-y|_\infty}$。这里使用 `disorder/stable.md` 涉及的固定切面，只在给定温度作此检验，不需要发散集连通或温度严格小于某个阈值。
* **正场**　[Reference.Positive.pair_le](../../../ONModel3D/StatisticalMechanics/Susceptibility/ShortArm/Reference/Positive/Result.lean) 在周期图上应用加权转动估计 `Kernel.torus_weighted`。取 $c=\log(1+h/(12\beta))$，得到 $T(x,y)\le (2/h)e^{-c|x-y|_\infty}$。所选周期足够大，盒内所有位移都等于它们的最短周期代表。

## 自由符号的有限盒

令 $Q_r=[-r,r]^3\cap\mathbb Z^3$，$S_r=\partial Q_r$ 是内壁。把外部自由分量对 $X$ 的作用写成非负耦合 $J_{ki}$。每个分量只对一个共同符号求和，所以 [Wire.action](../../../ONModel3D/StatisticalMechanics/Susceptibility/ShortArm/Wire/Definition.lean) 多出 $\sum_k\log\cosh(\sum_iJ_{ki}X_i)$。逐点有 $\sum_kJ_{ki}\le6\beta$，耦合只触及内壁。其余外部贡献是壁上的垂直场。

1. **复场比较**　按 `sign/julia.md` 的思路，在稳定多项式的两个实端点 $x$ 与 $x+u-v$ 间取曲线 $x+zu+zv/(1-2z)$。取锥内方向 $u,v$，上半平面内两项的系数均有正虚部，两个端点的切向量都是 $u+v$。[Julia.compare](../../../ONModel3D/StatisticalMechanics/Susceptibility/ShortArm/Julia/Result.lean) 将一元 Julia 不等式用于 $-D_w P/P$。[Response.compare](../../../ONModel3D/StatisticalMechanics/Susceptibility/ShortArm/Response/Result.lean) 取极限得到自旋积分比较。`Auxiliary.bound` 用带强二次惩罚的辅助球面自旋逼近自由符号。
2. **加墙和撤墙**　加上壁场 $b\sum_{i\in S_r}Y_i$。令 $T_b$ 为新横向核。另在 $y\in S_r$ 插入虚轴场 $-itX_y$，其中 $0<t\le1/4$。[Wall.pair](../../../ONModel3D/StatisticalMechanics/Susceptibility/ShortArm/Wall/Result.lean) 用正弦的一阶余项给出
    $$
      |T_b(x,y)|\le
      \frac{4(|b|+1)}t\sqrt{|S_r|\sum_{i\in S_r} T(x,i)}+t .
    $$
    此界允许任意实 $b$。固定 $n\le r\le n^8$，只在距壁至少 $n$ 的点使用。周期图上先取 $b=n^{200}$，任意逆幂的精度均可由原指数尾支付。
3. **内部开边**　给定自旋，盒内键独立地以 $1-e^{-2\beta(X_iX_j)_+}$ 打开。`Contact.pair_le` 用横核控制带两端振幅的连通率。若一端振幅低于 $d$，从该端出发的每条键以至多 $2\beta d$ 的概率打开。`Cost.reach_le` 按这些键求和，其余项付 $d^{-2}$，从而恢复到内壁的连通概率。
4. **同墙比较**　沿用 `response/insulate.md` 的强壁比较。[Clamp.compare](../../../ONModel3D/StatisticalMechanics/Susceptibility/ShortArm/Clamp/Result.lean) 对两张都有强壁的图比较归一化密度。要求所有壁点到 $e_j$ 的距离至多为 $n^{-40}$。例外概率小于任意指定的逆幂，在好集上可扣去把壁点换成 $e_j$ 所得的常量。故 $0\le F\le1$ 的连续测试满足 $\mathbb E_1 F\le(1+n^{-1})\mathbb E_2F+n^{-P}$，对任一预定 $P$ 和充分大的 $n$ 成立。用 `Reference.Slice` 先固定周期盒外自旋再积分，就能把周期图的内路上界传到带墙的自由符号图。
5. **回到实际测试**　没有接触内壁的分量可以整体翻号。[Reverse.pair_le](../../../ONModel3D/StatisticalMechanics/Susceptibility/ShortArm/Reverse/Result.lean) 因而用内路概率控制横核。对自由符号图撤去墙后，[Transfer.pairs 与 Transfer.reach](../../../ONModel3D/StatisticalMechanics/Susceptibility/ShortArm/Transfer/Result.lean) 分别给出横核和到壁概率的任意逆幂界。在任意固定的局部垂直实场下，符号正性使横核只损失一个固定因子。沿局部实场的线段比较配分函数，[Compare.of_pairs](../../../ONModel3D/StatisticalMechanics/Susceptibility/ShortArm/Compare/Result.lean) 得到同一窗口的 Laplace 测试与自由盒的差趋零。

## 混合符号与逐层计数

固定外盒半径 $R=n^8$。先把任意确定外自旋吸收到 $S_R$ 的场中。只记录 $Q_R$ 内部开边，记 $u(t)$ 为 $Q_t$ 中沿开边接到 $S_R$ 的点数的期望。这里所需的是内部到壁事件，外自旋已经通过原穿边能量进入自旋分布。

对 $n\le r<R$，只揭示两端都在 $Q_R\setminus Q_r$ 的键，记其中已开的键集为 $D$。写 $B$ 为 $S_{r+1}$ 上沿 $D$ 已接到 $S_R$ 的点数。由 [Score.difference](../../../ONModel3D/StatisticalMechanics/Susceptibility/ShortArm/Score/Contact.lean)，有 $\mathbb E B\le u(r+1)-u(r)$。

* [Orbit.free](../../../ONModel3D/StatisticalMechanics/Susceptibility/ShortArm/Orbit/Result.lean) 在外部没有指定轴场时，对每个外分量的符号平均，再在平移小盒内积分。开边强制两端同号，闭边的权重抵消键能中依赖符号的部分。由此把小盒化为 `Wire.Data`，保留分子和分母中的同一份记录。
* [Exchange.result](../../../ONModel3D/StatisticalMechanics/Susceptibility/ShortArm/Exchange/Result.lean) 恢复任意符号。只翻转外部已接到 $S_R$ 的分量，穿边作用至多改变 $12\beta B$。提取只读外部且不变于各点 $X$ 翻号的非负因子，得到两种未归一化质量的双向比较。每个方向的因子为 $e^{12\beta B}$。$B=0$ 时两份质量相等，零质量记录也包含在内。
* **分离小盒**　若 $Q_{r-n}$ 中有超过 $|Q_{2n}|k$ 个点经 $Q_r$ 内路接到 $S_r$，则可贪心选出 $k+1$ 个点，使其半径 $n$ 的盒两两不交。每盒的中心都接到自己的内壁。[Many.product](../../../ONModel3D/StatisticalMechanics/Susceptibility/ShortArm/Many/Product.lean) 逐盒应用自由符号估计，保留其余盒及原外部记录。单盒取 $n^{-100}$ 上界，所有中心的选法至多为 $|Q_{r-n}|^{k+1}$。
* **选择截点**　给定 $D$ 后取 $k=\lfloor24\beta B\rfloor$。分子与归一化各付一次比较因子。令 $y=|Q_{r-n}|\le n^{25}$，[Price.bound](../../../ONModel3D/StatisticalMechanics/Susceptibility/ShortArm/Price/Result.lean) 将尾项 $y e^{24\beta B}(y n^{-100})^{k+1}$ 压到 $n^{-2}$。截点以下的贡献至多为 $24\beta |Q_{2n}|B$。

对全部 $D$ 求和，[Charge.increment](../../../ONModel3D/StatisticalMechanics/Susceptibility/ShortArm/Charge/Average.lean) 给出

$$
 u(r-n)\le 24\beta |Q_{2n}|\,[u(r+1)-u(r)]+n^{-2}.
$$

充分大时，右侧增量的系数至多为 $n^4$。若 $u(2n+1)>1/n$，连续 $n^5$ 层相加，每经过 $n+n^5$ 层，$u-n^{-2}$ 至少放大 $n$ 倍。29 次仍在 $Q_R$ 中，却会超过总点数。[Charge.decay](../../../ONModel3D/StatisticalMechanics/Susceptibility/ShortArm/Charge/Result.lean) 因而得到 $u(2n+1)\le1/n$。这一步用分离小盒和幂次估计完成 `response/animal.md` 中唯一性所需的部分。此处不另行断言任意外界的指数单臂界或增长内盒的总变差速率。

## 从局部读数恢复完整自旋

取 $r=2n$。$B=0$ 的记录用自由符号比较，$B>0$ 的记录按 $u(2n+1)$ 控制。[Limit.uniform](../../../ONModel3D/StatisticalMechanics/Susceptibility/ShortArm/Limit/Result.lean) 证明在半径 $n^8$ 的盒上，任意确定外界的局部垂直场 Laplace 读数与半径 $2n$ 的同一个自由盒读数之差一致趋零。每个固定测试在每个精度下只需选一个这样的外盒，代入 Gibbs 方程就得到所有 Gibbs 态的该读数相同。

[Window.Laplace.fold](../../../ONModel3D/StatisticalMechanics/Susceptibility/ShortArm/Window/Fold.lean) 在有限实参数盒上识别除 $X$ 外的投影及 $|X|$ 的联合律。[Window.coordinate](../../../ONModel3D/StatisticalMechanics/Susceptibility/ShortArm/Window/Result.lean) 沿用 `response/diagonal.md` 的符号恢复步骤，以平移不变参考态补回符号。正场使用 `ExternalField.Recovery.eq_of_positive` 并旋转回指定方向。零场先用可和性排除自发磁化为正，再将参考态的零高度性质通过共同投影律传给任意竞争态。

最后，[Window.uniform](../../../ONModel3D/StatisticalMechanics/Susceptibility/ShortArm/Window/Uniform.lean) 把半径和外自旋作为联合指标，沿半径趋于无穷应用 `tendsto_windowMean_of_common`。因此零场 `UniformLimit` 适用于全部充分大的整数半径和任意连续有限窗测试，允许外界随半径变化。

## 提交与核验

| 提交 | 内容 |
| --- | --- |
| `77c6023cf`、`09c650172` | 固定窗识别、复场比较、周期参考图及自由符号 |
| `412804c75`、`08a2092cf` | 强壁、符号正性、振幅补回、开边计数与穿边代价 |
| `cacc5c6d7`、`353c48773` | 撤墙、逐层递推、外部分量平均、平移小盒及无接触记录 |
| `090b7fc2b` | 多盒乘积、计数期望、任意边界比较和两条题面定理 |

题面和定义冻结于 `28ff4356695d6bb923dbeff39b7486c4e8524092`。六份文件均通过 SHA-256 校验。四份共用定义只改导入前缀。`ShortArm.Definition` 取出本轮用到的 `UniformLimit`，与冻结原文逐字相同。在独立命名空间重建冻结定义后核对 50 项签名、48 项定义及投影体、42 组 `rfl` 等式和 `ClassifiesPhases` 的各字段。两套定义下两条原命题分别双向等价。两条声明头与冻结原文一致，Lean 核实了完整类型、实际来源及证明体，均无额外前提。

| 定理 | 题面指纹 | 证明及类型到达的本仓声明 | 其中定理 | 传递公理 |
| --- | --- | --- | --- | --- |
| `unique_of_summable` | `3000c8c7257b0ad5` | 9,900 | 8,056 | `propext`、`Classical.choice`、`Quot.sound` |
| `unique_in_field` | `3f8fda2444dc0ad5` | 9,793 | 7,963 | `propext`、`Classical.choice`、`Quot.sound` |

`Result` 的导入闭包有 2,281 个本仓模块，无环，源码和编译产物的本仓导入清单逐一相符。没有 `Challenge` 或 `SpinField.Planar` 依赖。两条定理的类型与实际证明合计到达 9,907 个本仓声明，含 8,063 个定理。未发现占位证明或未解析的本仓引用。

本轮新增 178 个 Lean 模块，全部进入上述依赖链。按名称去重后共 978 个常量，其中 833 个定理。分七批从不含本批模块的初始环境重放，已有的同名共享声明逐个核对同一性，均通过。两条终题还分别在不含另一条定理的环境中单独重放。本轮使用 Lean 4.37.0-rc1 本机核验，未运行 Comparator。

## 本地复核

在仓根按依赖顺序逐件使用 `.lake/dc/check <文件.lean>`。已有编译产物时，以下命令显示两条定理的完整类型、证明和主要输入的传递公理。

```sh
.lake/dc/check --stdin <<'LEAN'
module
import all ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Result
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Screen
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Charge.Result
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Orbit.Result
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Exchange.Result
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Transfer.Result
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Window.Result

open QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm
#check @unique_of_summable
#print unique_of_summable
#print axioms unique_of_summable
#check @unique_in_field
#print unique_in_field
#print axioms unique_in_field
#print axioms screen
#print axioms Transfer.pairs
#print axioms Orbit.free
#print axioms Exchange.result
#print axioms Charge.decay
#print axioms Window.uniform
#print axioms Window.coordinate
LEAN
```

下条命令只导入上游及 Lean 工具，从 `Result.olean` 取出证明体。每次从同一个初始环境开始，只提交一条待验定理给内核。

```sh
.lake/dc/check --stdin <<'LEAN'
module
import Lean
meta import Lean.Replay
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Screen
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Window.Result

open Lean

run_cmd do
  let ns := [`QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.unique_of_summable,
    `QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.unique_in_field]
  let src ← getEnv
  let env := src.toKernelEnv
  for m in src.header.moduleNames do
    if m.components.contains `Challenge then throwError "Unexpected module {m}"
  let p := ".lake/build/lib/lean/ONModel3D/StatisticalMechanics/Susceptibility/ShortArm/Result.olean"
  let data ← readModuleDataParts #[p, p ++ ".server", p ++ ".private"]
  let some (d, _) := data.back? | throwError "Missing module"
  for n in ns do
    if (env.find? n).isSome then throwError "Goal already present {n}"
    let some (.thmInfo th) := d.constants.find? (·.name == n) | throwError "Missing theorem {n}"
    if th.type.hasSorry || th.value.hasSorry then throwError "Incomplete proof {n}"
    let cs := ({} : Std.HashMap Name ConstantInfo).insert n (.thmInfo th)
    let result ← Lean.Kernel.Environment.replay cs env
    let some (.thmInfo out) := result.find? n | throwError "Missing result {n}"
    unless th.type == out.type && th.value == out.value do throwError "Mismatch {n}"
    logInfo m!"Kernel replayed {n}"
LEAN
```

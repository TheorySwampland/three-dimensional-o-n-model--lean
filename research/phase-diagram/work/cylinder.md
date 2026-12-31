# 有序长柱的横向振子谱

[Result](../../../ONModel3D/StatisticalMechanics/Cylinder/Result.lean#L19) 的 `QFTModel.ONModel3D.StatisticalMechanics.Cylinder.oscillator_spectrum` 已无条件证明。`3d9146a6c` 对每个 $N\ge2$、$\beta>0$、$m=m_*(\beta)>0$ 给出同一体刚度 $\rho$ 和首值列 $L\mapsto\mathrm{Vacuum.lead}(N,L,\beta)$，满足 `IsBulkStiffness` 与 `HasOscillatorSpectrum` 的全部六个字段。

题面与七份定义取自 `28ff4356695d6bb923dbeff39b7486c4e8524092`，题面指纹为 `a120a0495f9883c5`。按[题源和计数约定](../input/README.md#ordered-cylinder)从 `cf2f7114` 的 `doubling/oscillator.md`、`affinity.md`、`lag.md` 倒推。下文省略 [Cylinder](../../../ONModel3D/StatisticalMechanics/Cylinder/) 的命名空间前缀。[接续入口](#接续入口)说明有限周期估计与共同场窗，[收尾核验](#收尾核验)给出验收数据与重放命令。

## 体刚度与有限宽度

* `Bulk.exists_measured` 在给定的有序点选取同一个体刚度和响应律。用平面转动将磁化方向转入单位横向轴，其响应恰为该刚度。
* `Vacuum.vacuum` 给出每个正宽度的最大本征值 `Vacuum.lead`。紧自伴性和严格正核给出首波的单重性与全正交群不变性。`Stationary.law` 以首波平方加权，各层间的转移密度为 `Stationary.P`。
* `Degree.exists_embedding` 给出每个内部类型的最小次数无迹张量实现。`Casimir.exists_casimir` 沿题面指定的坐标平面求导，按不重复的坐标对求平方和。`Restriction.multiplicity_free` 对第一坐标轴的稳定子成立，含反射。`Fock.multiplicity_eq` 按原槽位对称条件将极化重数写成交织空间维数。

## 低能量覆盖

[Extension.coverage](../../../ONModel3D/StatisticalMechanics/Cylinder/Extension/Result.lean) 已独立证明。这里直接在转移核上实现虚角估计，避免用高次表示的逐项分类。设 $f$ 为严格正的首波，$b$ 为首值，$F$ 为能量 $E$ 的非零交织映射。把每一层同一坐标平面的转动复化，在 $L$ 次转移的每一步取半径 $1/(L\sqrt L)$。以 $f$ 加权的上确界范数下，实角部分保持 $f$，每步额外代价至多 $\exp(2\beta/L)$。另一方面实角上的作用为 $b^L e^{-LE}$ 乘以总转角的表示。Cauchy 导数估计给出

$$
\|F(D_{ij}v)\|_f\le e^{2\beta+B}\sqrt L\,\|Fv\|_f
\qquad (LE\le B).
$$

用两次后在 $\|Fv\|_f$ 取到最大值的点读 Casimir 方程，得 $c\le N^2 e^{4\beta+2B} L$。在最小无迹实现上，矩阵单位的平方和与槽位置换给出 $n^2\le N(c+n)$ 与 $c\le n(N-1)+n(n-1)$，见 `Rank.lower` 与 `Rank.upper`。前者推出覆盖，后者使有界次数范围中的平移量一致有界。

## 从热迹到计数

[Assembly.of_translation](../../../ONModel3D/StatisticalMechanics/Cylinder/Assembly/Trace.lean) 已将完整谱结论归约为保留横向平移的一致迹估计 `Assembly.Translation`。对同一宽度，`Spectral.twisted` 在半程核上写出转移谱和，`Projected.result` 做正交群特征标和动量投影，所得正是题面的副本重数。`Energy.trace` 以绝对可和的振子包络压住基本域外的动量。`Count.window` 在移位的指数坐标上取连续上下测试，逐个正整数时刻的热迹已足以推出最终的整数等式。`Singlet.cluster` 由此取出首簇，总重数十、零动量二，适用于 $N=2$。

## 保留平移的极限

`Frame.split` 将全正交群的 Haar 概率分解成首列方向与独立的稳定子标架。可测代表用首轴与目标向量差的正交补上的反射取得。`Character.bound_shift` 对任意强连续酉表示给出式 (4) 的整体估计，界中不出现随宽度增长的表示维数。

[Assembly.window](../../../ONModel3D/StatisticalMechanics/Cylinder/Assembly/Window.lean) 已将题面连同体刚度归约为 `Temperature` 与 `Oriented`，两者均只读有限周期实自旋。这里先固定长宽比，宽度取全体趋于无穷的偶数。

* `Affinity` 用第一层均值方向分解正交群作用。`Smoothing` 在稳定子上取正多项式核，使所需的检验落到固定维数。`Chart` 和 `Zoom` 按坐标平面逐个转动，`Rotor` 用高斯分部积分及换序误差恢复 Casimir 的指数因子。这些界可同时用于题面中所有随宽度增长的内部类型。
* `Mixture.integral_read` 把两段半程 $rL/2$、$RL/2$ 的归一化核乘积还原为时间长度 $ML$ 的周期分布，要求 $r+R=2M$。总质量恰为 $\Theta_M/\sqrt{\Theta_r\Theta_R}$。从两层同时读取零模方向差及每对非零相反动量的两种实分量。`Characteristic.model` 在同一空间计算极限高斯律的特征函数，零模方差为 $rR/(2\rho(r+R))$。
* `Hellinger.transfer` 用截断密度比把有限读数的弱极限转成亲和度估计。设 $q$ 是所保留的质量因子，$K$ 是密度比所需的矩界，$D$ 是截点，$\eta$ 是较长半程的亲和度亏损。误差至多为
    $$
        \epsilon+8\left(\sqrt{1-q}+\frac{\sqrt K}{D}+D^2\eta\right).
    $$
    `Truncation.local_input` 先定足够大的同奇偶 $R$，再定足够多的频率，最后让所有偶宽趋于无穷。$K$ 对 $R$ 只有多项式增长，$\eta$ 指数下降。
* `Gauge.Tilted.finiteLaw` 先对两层作共同转动，把首层平均自旋调到北极。首层均值为零的集合在零场下为零测集。此处的可测代表在北极连续，横向稳定子平均与任意选取代表给出同一结果。在正场下可由对称性略去稳定子平均。`Bias.remove` 只需两端模长平方误差乘总场趋于零。

## 有限周期输入

`Typical.exponential` 已给零场立方柱的固定精度指数集中。`Increment.bound` 由体响应给出 $j=\lfloor\sqrt L\rfloor$ 时层均值增量的锐上界，所需的频率尾由 `Band.of_limits` 归到立方压强误差与热迹多项式界。前者用 `Excess.input` 的三向加倍比较，后者用 `Shape.Relative.theta_le`。

## 接续入口

[Bulk.exists_measured](../../../ONModel3D/StatisticalMechanics/Cylinder/Bulk/Result.lean) 同时固定 $\rho$、$A$ 与 `Stiffness.ResponseLaw`，其中 $\rho A=m^2$。前次交接见 `7e11b0faa`。本轮从 `e20ffabc1` 继续，沿全部偶宽处理每个固定的正整数长宽比 $M$，包括 $M=1$。估计常数和宽度下限可以依赖 $M$。

本轮在 [Assembly.of_power_bounds](../../../ONModel3D/StatisticalMechanics/Cylinder/Refinement/Assembly.lean) 组合各项输入，然后调用原有 `Assembly.window`。原 [Assembly.of_bounds](../../../ONModel3D/StatisticalMechanics/Cylinder/Assembly/Estimate.lean) 要求 `Shape.Peaks` 的 $L^{-1/2}$ 误差。实际使用 [Shape.Power](../../../ONModel3D/StatisticalMechanics/Cylinder/Shape/Power.lean) 的 $L^{-a}$ 误差，并证明了相应的曲率估计和两层极限。`power_half` 说明 $a=1/2$ 时两个条件等价。本轮没有证明原中间估计的这个更强指数。终题没有这一速率要求，也不带这两种估计中的任何一项作为前提。

### 周期自旋与径向方差

写 $V=ML^3$、$H=hV$。按 `ordered/torus.md`、`ordered/thermal.md` 与 `thermal/band.md` 先在同一有限图上估计符号和块的涨落。

* [Selected.vector](../../../ONModel3D/StatisticalMechanics/Cylinder/Selected/Result.lean) 在固定精度下给出整盒平均自旋偏离 $m e_0$ 的 $C e^{-cH}$ 概率界。`Spread.bounds` 控制分散盒族的指数矩。`Posterior.estimate` 对实际自旋分布平均固定振幅的后验估计。[Tail.uniform](../../../ONModel3D/StatisticalMechanics/Cylinder/Tail/Result.lean) 先选与衰减阶数无关的小场上限，`Tail.radial_wide` 保留总场的对数级下端。
* [High.ordered 与 High.tail](../../../ONModel3D/StatisticalMechanics/Cylinder/High/Ordered.lean) 用同一截面上的预测与位移尾递推，给出中间尺度的任意阶多项式衰减和压强归约所需的远端估计。后者允许另两条边各自为 $L$ 或 $2L$，覆盖三向加倍。固定 $c>0$ 后，$h=\rho cL^\delta/(m L^2)$ 时，短边方向的周期距离至少为 $L/3$ 的横向核乘 $L^4$ 后一致趋零。
* `Resistance.anchored` 从二次谐波下尾与开链计数给出块内电导下界。`Depletion.wide` 用局部转移、场路径展开和两坐标转动控制截断对数差。为估计过多坏点的概率，[Spread.Family](../../../ONModel3D/StatisticalMechanics/Cylinder/Resistance/Spread/Family.lean) 选出在一条轴上坐标互异的点，先沿另一条轴走到错开的平面，再在各自平面内走完。共同偏移使首段之间、后段所在平面之间各自分离。联合负矩与路径代价尾界给出 [Resistance.full](../../../ONModel3D/StatisticalMechanics/Cylinder/Resistance/Result.lean)。
* `Parts.input` 将带权导数的行和、四阶矩及分部积分接到 `Blocks.Input`。以同一场和长宽比合并电阻、通量和剩余方差，[Radial.control_wide](../../../ONModel3D/StatisticalMechanics/Cylinder/Radial/Result.lean) 在 $C\log L\le H\le L\sqrt L$ 给出整柱平均自旋模长平方的方差界 $K^2/L^2$。收窄上端到 $L$ 得到 `Radial.control`。

### 同一场窗的谱估计

沿用 `thermal/casimir.md` 式 (3)、(4) 的场变量，令 $h=\rho t/(m L^2)$。为区分估计的范围和精度，取

$$
    d=\frac1{2000},\qquad a=\frac d{16},\qquad
    \delta=\frac d{512}<\frac a{16},\qquad T=L^d .
$$

[Propagate.ordered](../../../ONModel3D/StatisticalMechanics/Cylinder/Propagate/Ordered.lean) 先在 $L^{-d}\le t\le 2T$ 取得微分估计，再在 $L^{-\delta}\le t\le 2L^\delta$ 同时给出 `Shape.Power` 和 `Shape.Connected`。对每个坐标 $j\ne0$，归一化横向谱记为 $s_k(t)$，$w_k$ 为 `Shape.wave M k`，$u$ 为有限柱场磁化与 $m$ 的比值。

1. [Block.control](../../../ONModel3D/StatisticalMechanics/Cylinder/Block/Result.lean) 在 $L^{9/10}/2\le n\le L^{9/10}$ 给出平滑块均值平方和的方差上界 $CVL^{19/20}$。`Cone.fourth` 给出四阶量界。与红外估计合并，[Connected.result](../../../ONModel3D/StatisticalMechanics/Cylinder/Connected/Result.lean) 同时控制纵向响应与配对和的差及横向谱的 Riccati 余项。
2. [Mass.close](../../../ONModel3D/StatisticalMechanics/Cylinder/Mass/Result.lean) 在 $T/4\le t\le T$ 比较 $L$ 和 $2L$ 的同场磁化，并将三个方向的二阶矩与正场体刚度 $\rho(h)$ 比较，误差均至多 $1/L$。`Mass.tendsto_moment` 先固定正场取热力极限。变场时用统一的远端估计控制逐次加倍的误差。[Pole.tendsto_fieldStiffness](../../../ONModel3D/StatisticalMechanics/Cylinder/Pole/Result.lean) 用最初选定的响应律识别 $\rho(h)\to\rho$。
3. `Origin.bound` 与 `Propagate.normalized` 给出 $|u-1|\le C L^{-1/200}$、$s_0=u/t$ 和 $|u s_k'+s_k^2|\le C L^{-1/100}$。上端的 [Taylor.expansion](../../../ONModel3D/StatisticalMechanics/Cylinder/Taylor/Result.lean) 比较 $t^2(s_0-s_k)$ 和 $w_k\rho(h)/\rho$，误差至多 $C\,\mathrm{height}(k)^4 L^{-d/2}$。
4. [Propagate.calibration](../../../ONModel3D/StatisticalMechanics/Cylinder/Propagate/Jump.lean) 固定时间频率 $1$ 和横动量 $0$。两条微分式相减后，$t^2(s_0-s_k)$ 在最后四倍区间内只变动 $O(L^{-d/2})$。宽度 $2L$ 的上端场恰对应宽度 $L$ 的 $t=(2L)^d/4$。从任一充分大的偶宽出发，按加倍列求和，用已知体极限得到 $|\rho(h(T))-\rho|\le C L^{-d/2}$。
5. [Propagate.weighted](../../../ONModel3D/StatisticalMechanics/Cylinder/Propagate/Result.lean) 从上端向下比较 $t^2(s_k-1/(w_k+t))$。由 $0\le s_k\le u/t$，线性项的符号允许反向估计，直到 $L^{-d}$ 都保持 $C\,\mathrm{height}(k)^4 L^{-d/2}$ 的界。[Weighted.power](../../../ONModel3D/StatisticalMechanics/Cylinder/Frequency/Result.lean) 在高度 $L^{d/16}$ 处分频。低频用该界，高频用逆平方包络，纵向另用 `Longitudinal.bound`。由此得到整个基本频域的 $C L^{-a}$ 误差。

在较窄的场窗内，[Power.pairing_bound](../../../ONModel3D/StatisticalMechanics/Cylinder/Refinement/Comparison.lean) 把点态误差和逆平方包络插值。频率平方和的误差再乘 $L^{2\delta}$ 后至多为 $C L^{4\delta-a/4}$，磁化平方误差乘 $L^{4\delta}$ 后至多为 $C L^{5\delta-a}$。两个指数均为负。[Shape.Estimate.of_power](../../../ONModel3D/StatisticalMechanics/Cylinder/Refinement/Result.lean) 再用连通估计得到归一化曲率余项。配合 `High.shape`、`High.excess` 及 `Radial.pair`，得到长宽比 $M$ 与 $1$ 共用的压强窗口。

### 两层联合极限

按 `doubling/lag.md` 与 `doubling/affinity.md`，对每组正整数 $r\le R$、$r+R=2M$，沿用同一个 $\delta$，取 $t=L^{-\delta}$。固定有限横频集，对零模方向差和时刻 $0,rL/2$ 的各对非零横频实读数作任意实线性组合。[Temporal.power_limit](../../../ONModel3D/StatisticalMechanics/Cylinder/Sum/Variance.lean) 同时比较有限时间频率集与整个半开基本域的方差。用可和包络控制尾，`Green` 的求和式给出两层交叉项和零模方差 $rR/(2\rho(r+R))$。

[Temporal.weak](../../../ONModel3D/StatisticalMechanics/Cylinder/Temporal/Result.lean) 由联合特征函数得到实际正场分布的弱极限。[Orientation.tilted](../../../ONModel3D/StatisticalMechanics/Cylinder/Orientation/Result.lean) 再用未放大层均值的集中将两层一起转入首层标架，得到 `Gauge.Tilted`。在亲和度估计中，给定精度后先选充分大的辅助长宽比，再选充分多的横频，最后令偶宽趋于无穷。

## 收尾核验

### 本轮提交

| 提交 | 范围 |
| --- | --- |
| `8b525e9e2`、`e3934d121` | 选向、分散盒、条件符号、二次谐波与局部耗减 |
| `508bef9ba`、`27c6811f6`、`abfa633fd` | 频率求和、块协方差、横向微分式、纵向响应、曲率与压强归约 |
| `8d08caad8`、`02ed36f0b`、`f0af12918` | 路径电阻、块电导、径向估计、两层方差与场尺度比较 |
| `e0afed209`、`77ac60846`、`cb6774b46` | 位移尾、体刚度极限、首层定向、波数上界与有限柱二阶矩 |
| `3d9146a6c` | 上端刚度收敛速度、反向传播、共同场窗和 `oscillator_spectrum` |

### 题面与证明体

* **冻结定义**　题面和七份定义的 SHA-256 全部相符。解答仓的七份定义只调整了导入前缀。另在独立命名空间重建定义，核对了 88 项签名、84 项定义及投影体、72 组 `rfl` 等式和两项结构的字段。两套定义下的题面双向等价。`Result` 的声明头逐字匹配冻结题面，Lean 检验了完整类型、实际来源、证明体和无额外前提的 `example`。
* **题面量词**　同一份体刚度和真空首值列适用于全部六个字段。`vacuum` 与 `casimir` 确定归一化和二次 Casimir。`trace` 和 `count` 在 $D\sqrt L$ 的次数范围内对所有允许动量及其总和一致成立。计数窗口取 $LE-c/(2\rho L)\in(u,v)$，端点避开振子频率，结论为确切整数重数。`coverage` 覆盖每个有界 $LE$ 窗口。`singlet` 给出 $4\pi$ 首簇，总重数十、零动量二，允许有限宽度时分裂。
* **导入和公理**　终题闭包有 5,511 个本仓模块，无环，源码与编译产物的本仓导入清单全部相符。没有 `Challenge` 或 `SpinField.Planar` 依赖。从目标的类型与证明体递归追溯，按常量名去重后到达本仓 45,304 个声明，其中 37,899 个定理。未发现占位证明或未解析的本仓引用。`Radial.control`、`High.tail`、`Propagate.ordered`、`Temporal.weak`、`Orientation.tilted`、`Assembly.of_power_bounds` 及终题的传递公理均为 `propext`、`Classical.choice` 和 `Quot.sound`。
* **内核重放**　新增的 356 个模块都在终题导入闭包内。按名称去重后有 2,826 个常量，其中 2,371 个定理。终题实际引用其中 2,206 个声明，含 1,862 个证明。编译器生成的两个递归实现不在这条依赖链中。按导入顺序分 11 批，从不含本批模块的初始环境重放证明体，对已存在的共享声明逐一检查同一性。各批均通过，无待补项。本轮使用 Lean 4.37.0-rc1 本机核编和内核重放，未运行 Comparator。

### 本地复核

在仓根按依赖顺序对新增或改动的模块运行 `.lake/dc/check <文件.lean>`。已有编译产物时，以下命令检查完整题面、实际证明和主要输入的公理。

```sh
.lake/dc/check --stdin <<'LEAN'
module
import all ONModel3D.StatisticalMechanics.Cylinder.Result
import ONModel3D.StatisticalMechanics.Cylinder.Orientation.Result
import ONModel3D.StatisticalMechanics.Cylinder.Propagate.Ordered
import ONModel3D.StatisticalMechanics.Cylinder.Refinement.Assembly

open QFTModel.ONModel3D.StatisticalMechanics.Cylinder
#check @oscillator_spectrum
#print oscillator_spectrum
#print axioms Radial.control
#print axioms High.tail
#print axioms Propagate.ordered
#print axioms Temporal.weak
#print axioms Orientation.tilted
#print axioms Assembly.of_power_bounds
#print axioms oscillator_spectrum
LEAN
```

下一条命令只导入上游模块和 Lean 工具，先确认初始环境中没有待证声明，再从 `Result.olean` 的模块数据取出证明体交给内核，并核对重建后的类型和证明。

```sh
.lake/dc/check --stdin <<'LEAN'
module
import Lean
meta import Lean.Replay
import ONModel3D.StatisticalMechanics.Cylinder.Bulk.Result
import ONModel3D.StatisticalMechanics.Cylinder.Orientation.Result
import ONModel3D.StatisticalMechanics.Cylinder.Propagate.Ordered
import ONModel3D.StatisticalMechanics.Cylinder.Refinement.Assembly

open Lean

run_cmd do
  let n := `QFTModel.ONModel3D.StatisticalMechanics.Cylinder.oscillator_spectrum
  let env := (← getEnv).toKernelEnv
  if (env.find? n).isSome then throwError "Goal already present"
  let p := ".lake/build/lib/lean/ONModel3D/StatisticalMechanics/Cylinder/Result.olean"
  let parts ← readModuleDataParts #[p, p ++ ".server", p ++ ".private"]
  let some (d, _) := parts.back? | throwError "Missing module data"
  let #[.thmInfo th] := d.constants | throwError "Unexpected module contents"
  unless th.name == n do throwError "Wrong theorem"
  if th.type.hasSorry || th.value.hasSorry then throwError "Incomplete proof"
  let cs : Std.HashMap Name ConstantInfo := ({} : Std.HashMap Name ConstantInfo).insert n (.thmInfo th)
  let out ← Lean.Kernel.Environment.replay cs env
  let some (.thmInfo replayed) := out.find? n | throwError "Missing theorem"
  unless th.type == replayed.type && th.value == replayed.value do throwError "Mismatch"
  logInfo m!"Kernel replayed {n}"
LEAN
```

### 前次核验

2026-12-28 接续时，`Cylinder/` 下有 169 个未提交模块。分批收录这些模块，另用 4 个模块完成局部转移，用 1 个模块合并同一周期的估计。各批次的依赖入口如下。

| 提交 | 范围 |
| --- | --- |
| `9cf1ce7c`、`1ecf0b11`、`790a9dfc` | 块四阶矩、随机截面、有场压强比较 |
| `77a153a1`、`1d72b0c4` | 截面预测、固定振幅下的符号协方差与交叠界 |
| `bfa76b4f`、`7d67736c`、`4225df88` | 长方体高斯支配、二次谐波测试、频谱到曲率的归约 |
| `634e8e8f`、`06b71116`、`2d3e3102` | 场路径、条件符号导数、径向方差与撤场端点 |
| `e98364d9`、`1cd159e3`、`012cf74c` | 局部转移、共同入口、解决联合导入时的名称冲突 |

严格单文件核验沿用有效缓存，改动及受影响的下游按依赖顺序增量检查。联合导入 14 个末端模块，覆盖本批 174 个文件。四阶量中的中心化函数名为 `Shape.centeredValue`，保留 `Shape.deviation` 指层均值偏差事件。按源码显式声明及实例共核对 1006 项，含 780 条定理。公理依赖只涉及 `propext`、`Classical.choice`、`Quot.sound`。本批没有运行 Comparator。

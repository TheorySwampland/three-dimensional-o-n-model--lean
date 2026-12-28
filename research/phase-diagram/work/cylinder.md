# 有序长柱的横向振子谱

按[入口](../ENTRY.md#有序长柱的横向振子谱)与[输入](../input/README.md#ordered-cylinder)，原题固定在 `a3f09eb7`。已对照现行题面 `b2fb4822`，`oscillator_spectrum` 的完整类型未改，指纹为 `a120a0495f9883c5`。四个长柱定义文件及 `SpinSpectrum.lean` 只调整了导入前缀。参考稿为 `cf2f7114` 的 `doubling/oscillator.md` 和 `affinity.md`。解答位于 [Cylinder](../../../ONModel3D/StatisticalMechanics/Cylinder/)，下文省略前缀 `QFTModel.ONModel3D.StatisticalMechanics.Cylinder`。

**原题仍未闭合。** 接续时从 [Assembly.of_bounds](../../../ONModel3D/StatisticalMechanics/Cylinder/Assembly/Estimate.lean) 开始。该定理在下文列出的有限周期估计成立时，给出共用同一体刚度和同一首值的全部谱结论。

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

[Assembly.of_bounds](../../../ONModel3D/StatisticalMechanics/Cylinder/Assembly/Estimate.lean) 的响应律参数由 `Bulk.exists_measured` 给出。用它固定 $\rho,A$，其中 $\rho A=m^2$，$m=m_*(\beta)>0$。剩余输入按下面的量词给出。

* 每个正整数 $M$ 都需 [Radial.Control](../../../ONModel3D/StatisticalMechanics/Cylinder/Radial/Control.lean)。写 $V=ML^3$，$H=hV$。对全部充分大的偶宽及 $C\log L\le H\le L$，整柱平均自旋的模长平方须有方差上界 $K^2/L^2$。
* 每组正整数 $r\le R$、$r+R=2M$，需选出同一个 $0<\delta<1/32$，同时满足 `Assembly.Bounds` 和 [Gauge.Tilted](../../../ONModel3D/StatisticalMechanics/Cylinder/Gauge/Result.lean)。不同组可以使用不同的 $\delta$。压强归约只用 $r=R=M$ 的情形。一般配对还要用到该组的下端径向误差。

### 同一场窗的四项估计

场强取 $h=\rho t/(m L^2)$。表中 `Peaks` 与 `Connected` 都需同时在时间长为 $ML$ 与 $L$ 的两个周期柱上成立。

| 待证输入 | 精确范围与已接通的步骤 |
| --- | --- |
| [High.Tail](../../../ONModel3D/StatisticalMechanics/Cylinder/High/Definition.lean) | 固定 $c>0$，$t=cL^\delta$。短周期方向的周期距离至少为 $L/3$ 时，横向核乘 $L^4$ 一致趋于零。其余两边各取 $L$ 或 $2L$。由 `High.shape`、`High.excess` 给出相对压强和加倍压差。 |
| [Shape.Peaks](../../../ONModel3D/StatisticalMechanics/Cylinder/Shape/Peak.lean) | 对 $L^{-\delta}\le t\le 2L^\delta$ 及整个基本频域，归一化纵向谱以零为主项，横向谱以 $1/(\operatorname{wave}_M(k)+t)$ 为主项。误差至多 $C/\sqrt L$，另需 $CL^\delta/\operatorname{height}(k)^2$ 的谱上界。 |
| [Shape.Connected](../../../ONModel3D/StatisticalMechanics/Cylinder/Shape/Connected.lean) | 同一场窗内，磁化平方乘纵向响应与 $m^2$ 乘配对和之差为 $o(L^{-2\delta})$。与上一项合用，`Shape.Estimate.of_peaks` 给出曲率余项。现有 `Shape.Cone`、`Shape.Block` 只定义候选证明需要的四阶量和中间尺度方差界，仍需证明两界及其到 `Connected` 的推导。 |
| [Gauge.Tilted](../../../ONModel3D/StatisticalMechanics/Cylinder/Gauge/Result.lean) | 在 $t=L^{-\delta}$，首层定向后，时刻 $0,rL/2$ 的零模方向差与每个有限频率集的实读数须联合弱收敛到 `Mixture.model` 的嵌入律。零模方差为 $rR/(2\rho(r+R))$。模型特征函数已由 `Characteristic.model` 给出，实际正场柱的联合律尚需推导。 |

`Assembly.Bounds.data` 将前三项接到 `Shape.Data`。`Radial.pair` 再用两种长宽比的 `Control` 得到 `Shape.SmallEndpoint`，由 `Assembly.Bounds.window` 得到整个压强窗口。若场尺度分别选取，仍可使用 `Assembly.window` 的两项原接口。

### 条件符号与径向估计

建议先接两条支线共用的正场选向与条件符号尾。研究稿在 `cf2f7114` 的 `research/ising-to-o-n/work/uniform-phase-diagram/ordered/` 和 `research/phase-diagram/work/thermal/`。所有长宽比常数允许依赖固定的 $M$。

* [Selected](../../../ONModel3D/StatisticalMechanics/Cylinder/Selected/) 已有偶长方体的有场高斯支配 `gaussian`、零场整盒均值的二阶矩下界 `lower`、长度平方上尾 `radius` 及场配分比下界 `factor`。按 `ordered/torus.md` 式 (4) 合并，仍需在固定精度下证明向量均值偏离 $m e_0$ 的概率至多为 $C e^{-c h V}$，再用式 (5) 对分散盒族的和控制指数矩。
* [Posterior](../../../ONModel3D/StatisticalMechanics/Cylinder/Posterior/) 已证 `marginal_le`、`sparse`、`Family.cov_le`、`overlap_bound` 和 `post_mass`。还需对实际自旋律积分，控制全部候选盒族并截断到有限周期。上端需要 [Displacement.Posterior](../../../ONModel3D/StatisticalMechanics/Cylinder/Displacement/Definition.lean) 的倾斜轴版本，径向估计需要 [Radial.Tail](../../../ONModel3D/StatisticalMechanics/Cylinder/Radial/Tail.lean) 的纵轴版本，后者必须保留总场为对数级的下端。
* 上端已有 [Cuts.cuts](../../../ONModel3D/StatisticalMechanics/Cylinder/Cuts/Result.lean) 与 [Displacement.prediction_step](../../../ONModel3D/StatisticalMechanics/Cylinder/Displacement/Step.lean)。按 `ordered/thermal.md` 式 (2) 接截面预测与位移尾递推，得到 `High.Tail` 仍是缺口。
* 径向一侧已有 `Conditional.variance_est`、`Conditional.Budget.bound_f` 和 [Conditional.Moves.cov](../../../ONModel3D/StatisticalMechanics/Cylinder/Conditional/Differentiate.lean)。按 `thermal/band.md` 式 (2) 补带权导数的行和四阶矩与分部积分恒等式，构造 [Blocks.Input](../../../ONModel3D/StatisticalMechanics/Cylinder/Blocks/Definition.lean)。[Radial.prepared](../../../ONModel3D/StatisticalMechanics/Cylinder/Radial/Prepared.lean) 已将该接口、残余方差、通量等式和代表点电阻估计接到 $O(L^{-2})$ 的方差界。仍需在总场窗口统一常数以得到 `Radial.Control`。
* 电阻一侧的三个目标见 [Sign.Source](../../../ONModel3D/StatisticalMechanics/Cylinder/Sign/Source.lean)。`Quadratic.separator` 已给出单点二次谐波 $Q_j=s_0^2-s_j^2$ 的分离测试，局部下尾 `Quadratic.Longitudinal`、`Quadratic.Lower` 与开链计数到 `Sign.Anchors` 尚待接合。`Sign.M_le_level` 已将路径抽取后的比较写成截断对数差，`Sign.Data.drag_pair` 允许两条路线重叠。还缺 `ordered/depletion.md` 式 (3) 对应的 `Sign.Depletion`，以及按 `ordered/resistance.md`、`weighted.md` 从两项块估计得到 `Sign.Uniform` 的证明。

[Surface.transfer](../../../ONModel3D/StatisticalMechanics/Cylinder/Surface/Result.lean) 已完成 `Depletion` 所需的局部转移。对任一零场 Gibbs 态 $\pi$、任意 $\kappa>0$ 和充分大的 $R$，只要周期投影在 $Q_{R+2}$ 上单射且 $0\le h\le\kappa/1000$，每个只读 $Q_R$ 的连续非负函数的周期场期望至多为 $e^{\kappa R^3}\pi(F)$。证明先在 $Q_{R+1}$ 内撤场，保留窗外场。对内窗使用零场更新恒等式和 `Infrared.integral_le_of_resamplesWindow`，再付两次内窗场量。此处无需 $\pi$ 平移不变。

### 频率与两层极限

按 `thermal/casimir.md` 式 (3)、(4) 接 `Peaks` 与 `Connected`。频率编号和基本域见 [Shape.Fourier](../../../ONModel3D/StatisticalMechanics/Cylinder/Shape/Fourier.lean) 与 `Shape.Label`。非零模的读数以 $L\sqrt V$ 为分母，[Shape.mode_re 与 Shape.mode_im](../../../ONModel3D/StatisticalMechanics/Cylinder/Shape/CenteredMode.lean) 将实部、虚部写成已中心化的投影。中间尺度的 `block` 对全部位置、全部分量的块均值求平方和，场窗和尺度的具体要求见 [Shape.Block](../../../ONModel3D/StatisticalMechanics/Cylinder/Shape/Block.lean)。

两层极限参照 `doubling/lag.md` 第 65–94 行及 `doubling/affinity.md`，沿全部偶宽取极限。时间频率求和可复用 [Green.Result](../../../ONModel3D/StatisticalMechanics/Cylinder/Green/Result.lean) 的 `cross_sum`、`variance_sum`、`difference_sum`。还需控制高时间频率尾、证明有限维高斯收敛，并把原始层读数转成 `Gauge.test` 的共同标架。保留先固定有限频率集取宽度极限，再处理辅助长宽比的次序。

## 收尾核验

2026-12-28 接续时，`Cylinder/` 下有 169 个未提交模块。分批收录这些模块，另用 4 个模块完成局部转移，用 1 个模块合并同一周期的估计。各批次的依赖入口如下。

| 提交 | 范围 |
| --- | --- |
| `9cf1ce7c`、`1ecf0b11`、`790a9dfc` | 块四阶矩、随机截面、有场压强比较 |
| `77a153a1`、`1d72b0c4` | 截面预测、固定振幅下的符号协方差与交叠界 |
| `bfa76b4f`、`7d67736c`、`4225df88` | 长方体高斯支配、二次谐波测试、频谱到曲率的归约 |
| `634e8e8f`、`06b71116`、`2d3e3102` | 场路径、条件符号导数、径向方差与撤场端点 |
| `e98364d9`、`1cd159e3`、`012cf74c` | 局部转移、共同入口、解决联合导入时的名称冲突 |

严格单文件核验沿用有效缓存，改动及受影响的下游按依赖顺序增量检查。联合导入 14 个末端模块，覆盖本批 174 个文件。四阶量中的中心化函数名为 `Shape.centeredValue`，保留 `Shape.deviation` 指层均值偏差事件。按源码显式声明及实例共核对 1006 项，含 780 条定理。公理依赖只涉及 `propext`、`Classical.choice`、`Quot.sound`。本批没有运行 Comparator。

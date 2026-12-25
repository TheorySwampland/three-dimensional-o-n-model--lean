# 大分量数的固定中心

目标是对所有 $N\ge852$ 无条件证明 `∃! ν, IsFreeBoundaryState (criticalBeta N) ν`。中间定理对任意 $\beta>0$、$m_*(\beta)=0$ 成立，给出 `IsFreeBoundaryState β (isotropicState N β)`。

数学依据是 [three-dimensional-o-n-model](https://github.com/TheorySwampland/three-dimensional-o-n-model/tree/d2f15a3e53cdcba391420671ad2a771ddcdeace4/research/ising-to-o-n/work) 的 `uniform-phase-diagram/ordering/bubble.md` (1) 和 `center/{smooth,angle,predict,frequency,enlarge,decay}.md` 及其上游。以下路线保留原稿指数，几处改用更短的证明。Lean 放在 `ONModel3D/StatisticalMechanics/FixedCenter/Large/`，检查命令是 `.lake/on/check <文件>`（未跟踪的本地脚本，用法同 XY）。

## 指数

* $\alpha=1/125$，$\theta=\alpha/(1+\alpha)=1/126$。
* 窗口 $l=t^{-p}$ 要求 $\tfrac32a<p<\tfrac49\theta=\tfrac2{567}$，故 $a<a_*=4/1701$。
* 只用 $r=426$ 个两两正交的内部平面，$852\le N$ 即可。$426\cdot4/1701>1$，因此各处指数都不能再损失。

## 记号

公共定义在 `Large/Definition.lean`。$\pi$ 是 `isotropicState N β`。`Covering` 是一列有限商格，核最终被任一正整数整除。普通环面、各向异性环面和斜环面
$\Gamma_M=\langle(M/2,M/2,0),(M,-M,0),(0,0,M)\rangle$ 在 $M=2\cdot n!$ 时都属于这一类。

* `gain` 是表 $a$ 的纯虚转角引起的对数配分增量，在 $e$ 上转过 $-\mathrm i a_e$。
* `curvature` 是 `gain (t a)` 在零点的二阶导数，即接触项减角流方差。
* $K_{ij}$ 是横向二点，$M_{ij}=\langle X_iX_j-Z_iZ_j\rangle$，都给定隐藏平面以外的坐标。

$m_*=0$ 时，任一 `Covering` 上场强趋零的场态都局部趋于 $\pi$，不需要场强与边长的相对速度，因为每个聚点都是平移不变零场 Gibbs 态。所有有限体积误差都先固定 $t$ 再送体积趋于无穷。

## 接口

除另注外，变量满足 `4 ≤ N.val`、`0 < β`、`spontaneousMagnetization N β = 0`、`i ≠ j`。各模块在自己的 `Result.lean` 中给出下列结论，名称可按需要调整，量词不减弱。

```lean
-- Response
∃ C > 0, ∀ (c : Covering) (e : Fin N) (h : ℝ), 0 < h → h ≤ 1 → ∀ᶠ n in atTop,
  magnetization (fieldState β (c.map n) e h) e ≤ C * h ^ (1/125 : ℝ)
∃ C > 0, ∀ (c : Covering) (e : Fin N) (h : ℝ), 0 < h → h ≤ 1 → ∀ᶠ n in atTop,
  Real.log (fieldFactor β (c.map n) e h) ≤ C * h ^ (126/125 : ℝ) * Fintype.card (c.Cell n)

-- Angle：a 有正周期 r，box l 是内盒边数，Q 只依赖 l, d
∀ p, 0 < p → p < 2/567 → ∃ δ > 0, ∃ C t₀ > 0, ∀ t, 0 < t → t < t₀ → let l := ⌈t^(-p)⌉₊
  ∃ (d : ℕ) (Q : 内盒边的实矩阵), Q.PosSemidef ∧ ‖Q‖ ≤ C ∧ Q.trace ≤ C * l^2 / d ∧
    ∀ c a, |a| ≤ 1 → a 以 r 为周期 → ∀ᶠ n in atTop,
      torusGain β (c.map n) i j (t • descend (c.map n) a) ≤
        t^2/2 * card * (每个平移 x mod r 上 l⁻³ (latticeCurvature a_x + a_x ⬝ᵥ Q *ᵥ a_x) 的平均 + C * t^δ)

-- Spectrum（合并 Fold 与 Angle）：Recursion.lean 的 FrequencyBound β i j
-- Charge，852 ≤ N.val，不需要零磁化：Recursion.lean 的 ChargeBound β i j、HasRate β i j
-- 有界性：∃ K, RateBounded β i j K

-- Cylinder，不需要零磁化。cross 是 Prism.Spectrum 中的量
∃ C, ∀ (M W : ℕ) (μ : ℝ), W = 2*L+1 → W ∣ M → 0 < μ → μ ≤ 1 → 2 ≤ L →
  b = rate β i j M μ + C / (L*μ^2) → ∀ m,
    cross (spin N (face k L) hβ.le).pressure L m ≤ 4*L*b*(log L)^2 的显式上界 + 低阶项
```

## 模块

### Plane

给定隐藏平面以外坐标后的圆周图，耦合 $J_{ij}r_ir_j$，场 $h_ir_i\ge0$ 沿 $X$。

* $M_{ij}\ge0$，$K_{ij}\ge0$，$m_i=\sum_jh_jK_{ij}$，$A_i=M_{ii}=\sum_jh_jH_{ij}$，$H_{ij}=\langle X_iZ_iZ_j\rangle$。
* $D=mm^{\mathsf T}-M\succeq0$。令 $\Phi(p,q)=\mathbb E\exp(\frac12\sum(p_iz_i+q_i\bar z_i)+S)$，它在 $\Re p_i,\Re q_i>0$ 上无零点。对实向量 $v$ 及 $\epsilon=x+\mathrm iy$，$y\ne0$，取 $\tan\varphi=x/y$，由整体转动 $\Phi(p+\epsilon v,q)=\Phi(e^{\mathrm i\varphi}(p+\epsilon v),e^{-\mathrm i\varphi}q)\ne0$。逼近多项式因而只有实根，沿 $v$ 的对数二阶导数非正。
* $A_i\ge m_i^4$，$M_{ij}\ge A_im_j/(2m_i)$，$M_{ij}\ge2A_iK_{ij}$，$0\le H_{ij}\le m_iK_{ij}$。
* 全模型的两条横轴满足 $0\le\mu(Y_iZ_iY_jZ_j)\le G_{ij}^2$，由同一无零区及 Newton 不等式。
* 纯虚转角的正流展开：`ratio` 不小于一，关于表偶且对数凸，$\log R(a)\ge\frac12\,$`curvature`。实转角不增大配分，故 $\mu e^{\sum v_bj_b}\le e^{C|v|^2}$。

### Projection

隐藏平面 $(X,Z)$，可见坐标 $z$，场 $h>0$ 沿 $X$，另有可见势 $B(z)$。$\mathcal L\psi=\sum_i(h z_i\cdot w_i-m_ig_i)$，$w_i=\partial_i\psi$。

* 平方恒等式见 center-kernel/projection.md (7) 和 center/transport.md (2)。若 $\|\nabla^2B\|\le h/4$，则 $\|\mathcal L\psi\|^2\ge\frac h2\mathbb E\sum m_i|w_i|^2$。$B=0$ 时还保留 $\mathbb E\sum M_{ij}\|\partial_jw_i\|^2$。
* 像的稠密性：在球面乘积上，多项式按总次数的正交投影记为 $P_k$。转动生成元在次数至多 $k$ 的空间上范数至多 $k$，因为沿单参数转动是次数至多 $k$ 的三角多项式。权的展开各项带宽有限且系数超指数小。用缓变截断 $\zeta(k/R)$ 对称化 $\langle u,B\psi\rangle=0$，得 $\langle A_Ru,BA_Ru\rangle\to0$。
* 结果是 $\operatorname{Var}F\le\frac2h\mathbb E\sum_i|\partial_iF|^2$，$F$ 只读可见坐标，概率含 $e^B$。

### Response

* 半径混合：场 $h$ 下可见坐标的边缘是零场变半径模型的混合。令 $t_i=1-|s'_i|^2$，一分量权 $g_h(t)$ 的 Laplace 变换为 $c\det(\Lambda-J/2)^{-1/2}\exp(\frac14h^{\mathsf T}(\Lambda-J/2)^{-1}h)$，比值是正测度的 Laplace 变换。
* 由此 $2\mathbb EK_{ij}^4\le\mu(Y_iZ_iY_jZ_j)\le G_{ij}^2$。零场时换 $X,Y$ 两轴，再给定 $(Y,Z)$ 平面以外坐标用 $C_2\ge C_1^4$。
* arm/rotation.md (2)：$h\operatorname{Var}\sum f_iY_i^2\le C(h\sum_jG_{0j}^2)^{1/9}\sum f_i^2$。
* $h\sum_jG_{0j}^2\le C\sqrt{hM}+M^2/(hV)$ 用周期高斯支配。
* $a_L(h)=1-N\mu Y_0^2$ 满足 $a_L(0)=0$，$a_L(h)\ge M_L^4$。先由选态令 $a_L(h_0)$ 任意小，再从固定 $h_0$ 积到 $h$，得 $M\le Ch^{1/125}$。
* 对任意 `Covering`，平移不变场态的磁化用 Jensen 与压强割线比较，得同一上界。

结论：存在 $C$，对每个 `Covering`、$0<h\le1$，最终有 $M(h)\le Ch^{1/125}$ 及 $|T|^{-1}\log\langle e^{hS}\rangle\le Ch^{126/125}$。

### Window

设 $Y_x$，$x\in\mathcal P$，读至多 $k$ 点的平面投影 $u$，各窗不相交，$|Y_x|\le A$，类型有限。记 $\rho=|\mathcal P|/|T|\le1/k$。取 $0<\sigma\le1$、$0<h\le1$，$sA\le c\sigma^2h$。对充分大的商格有
$$
 \frac1{|T|}\log\mu e^{s\sum(Y_x-\mu Y_x)}
 \le C\Big[\rho\big(sA\sqrt k\sigma^2+s^2A^2\big)+h^{1+\alpha}
      +\frac{sA\sqrt\rho\,h^{\alpha/2}}{\sigma}+\frac{\rho s^2A^2}{h\sigma^2}\Big].
$$

* 单点核 $P$：加方差 $\sigma^2$ 的 Gaussian 噪声，再按投影先验 $q\propto(1-|u|^2)^{(N-4)/2}$ 抽后验。由 Tweedie 公式，$\|Pf-f\|_{L^2(q)}\le C\sigma^2$，对单点条件密度 $f$ 一致。
* 用 Hölder 把 $Y=(Y-PY)+PY$ 分开。前者逐独立点集作条件矩母函数，条件均值至多 $CA\sqrt k\sigma^2$。
* 后者是 $u$ 的整函数，沿单位方向一阶、二阶导数至多 $A/\sigma$、$CA/\sigma^2$。置 $P(h,x)=|T|^{-1}\log\mu e^{hS+xF}$，$S$ 沿一根隐藏轴。$P(0,x)\le P(h,x)$，二阶导数用 Projection，均值差用 $|\operatorname{Cov}(F,S)|$ 从小场积分。

这一步直接给对数矩母函数，不经过相对熵、最优输运和总变差耦合。

### Angle

* 块 $D$ 边长 $l$，中心按 $l+1$ 排列，恰好铺满商格。给定平面半径和块外平面投影后，各块角独立。$V_D$ 是条件角流方差，截为 $\min(V_D,Rl^3)$。
* $|T|^{-1}$`gain`$(ta)\le\frac{t^2}2|T|^{-1}\mu\sum_D(C_D-V_D)+Ct^{2+\delta}$，$|a|\le1$。用 Window，$s=t^2/2$，$A=CRl^3$，$k=(l+2)^3$，$h^{1+\alpha}=t^{2+\epsilon}$，$\sigma^2=l^{-3/2}t^\epsilon$。条件归结为 $l^{9/2}\ll t^{-2\theta}$。
* 体极限后 $\pi(C_D-V_D)=(a_D,\mathcal Ka_D)+(a_D,Pa_D)$，$P$ 是给定块外资料的角流预测。换成去掉 $d$ 层的内盒只差 $Cl^3\sqrt{d/l}$。
* $0\preceq P\preceq C$，$\operatorname{Tr}P\le Cl^2/d$。给定半径与外部角后，内盒角的条件密度相对其边缘至多 $e^{Cl^2/d}$，用全对齐扭转。取 $x_b=\langle j_b\mid w\rangle$，由 Jensen，$\gamma|x|^2\le Cl^2/d+C\gamma^2|x|^2$。

### Fold

* 循环折叠引理：有限标号集上，$\Phi(u)\le\frac12(\Phi(u^+)+\Phi(u^-))$ 对所有切口成立，则 $\Phi(u)\le\Phi(\text{常标号})$，标号取自 $u$。取相邻相等数最多的极大者。
* 普通环面沿第二、三方向的半整面折叠，把常表 $e_1$ 变成 $g_{L_2}(x_2)g_{L_3}(x_3)e_1$，$g_L$ 每 $L$ 格换号。
* 再作一次 $x_1+x_2=j$ 与 $j+M/2$ 的两面 Cauchy 到斜环面，随后按 $L'$ 层作循环折叠。所得表在相邻斜层交替为 $g g e_1$ 与其镜像 $\mp g g e_2$。
* 只比较对数配分，零表的归一化差 $O(M^2)$。

### Spectrum

* 环面 $\mathbb Z_n\times\mathbb Z_M^2$ 上，时间反射正性给 $\widehat{\mathcal K}_{11}(\omega,u)\le\widehat{\mathcal K}_{11}(0,u)$，横向正转移的谱分解给关于 $|u_2|,|u_3|$ 不减。
* 主项：$A_1,A_2$ 为内盒上的两类斜层部分。平移模 $\|\tau_{he_2}A_1-A_1\|^2\le C(h/L_2+h/L'+h/l)|D|$ 控制高频。$\|A_2+\tau_{L_2e_1}A_2\|^2$ 小，$A_1$ 沿 $e_1$ 平缓，故交叉项小。得 $|D|^{-1}\mathbb E(A,\mathcal KA)\le\widehat{\mathcal K}_{11}(0,\kappa,\kappa)+Ct^\delta$，$\kappa=t^a$。
* 预测项：对 $L_2,L_3\in[\ell,2\ell)$、$L'\in[\ell',2\ell')$ 及平移取平均。低谐波部分的协方差范数至多 $Ct^{-\epsilon}\ell^2\ell'$，其余部分的每点质量至多 $Ct^\epsilon$。用频率计数，$\ell\ll\ell'\ll l\le\ell^2$。
* $\kappa=\pi/q$，$q=\lceil t^{-a}\rceil$，$\ell=t^{-a-\epsilon}$，$\ell'=t^{-a-3\epsilon}$，$2p>3a+O(\epsilon)$。

结论：对每个 $a<4/1701$ 有 $\delta>0$ 使 $f_M(t)\le\widehat{\mathcal K}^{(n,M)}_{11}(0,\kappa,\kappa)+Ct^\delta+o(1)$，$f_M(t)=2t^{-2}M^{-2}\log(\lambda_{t,M}/\lambda_{0,M})$，$\lambda$ 为周期截面 $\mathbb Z_M^2$ 上转移的范数。

### Charge

* 荷合并：$\|\mathcal Te^{\mu Q(T)}\|\le\|\mathcal Te^{\mu Q_1}\|$，$T=\sum_{j\le r}J_j$。单项式 $v$ 在非负 Fourier 系数锥内受 $F_R=\exp(R\sum_x\sigma_0\cdot s_x)$ 支配。$e^{n\mu Q(T)}F_{R\sigma_0}$ 只读正交对 $(\sigma_0,T\sigma_0)$，由 $O(N)$ 不变性等于单平面的值。对稠密的 $v$ 得 $\langle v,\mathcal A^nv\rangle\le C_v\Lambda^n$，再用对数凸性。
* 平面两两配对成四维块，$I=J_1+J_2$，$K$ 为反交换的复结构。表 $\cos\varphi\,I+\sin\varphi\,K$ 由实转动得到。正定阵 $U=\cosh\mu-\mathrm i\sinh\mu(\cos\varphi I+\sin\varphi K)$ 与其镜像的几何平均是 $\exp(-\mathrm i\mu'I)$，$\tanh\mu'=\tanh\mu\cos\varphi$。单步核 $\prod e^{\beta s\cdot Us'}$ 的二次型对几何平均满足 Cauchy 式。
* 三线定理给 $\log\|e^{V/2}K_{e^{-\mathrm itT}}e^{V/2}\|$ 关于 $(t,V)$ 联合凸。过渡层宽 $d$，边长 $l$，得 $(1-b)g_M(\eta)+C/(bld)$，$\mu=(1-b)\eta$。
* 下界用 `curvature`，棋盘表与 $v(x_2)v(x_3)$ 的差至多 $Cd/l$，其频率绝对值不小于 $\pi/l\ge\kappa$。
* 结论：$r\widehat{\mathcal K}_{11}(0,\kappa,\kappa)\le(1+\epsilon)f_M(\eta)+C\epsilon^{-2}(\kappa/\eta)^2+o(1)$，$r=426$，$\kappa<\eta\le1$。

### Cylinder

* center-plane/tilt-cost.md (1)：自由方截面 $S=W^2$，两端任意非负同轴场和延伸，$nT/S\le f(\mu)+C\mu^{-2}(1/n+1/W)$。
* ising-ii/center.md (3)、(4)：末项常数换成 $b_L$，积分得所有延伸长度 $m$ 一致的 `cross … L m ≤ q L`，$q_L\le CLb_L\log^2L+o(L\log L)$。接 `Prism.Spectrum.rate_of_end_bound`。

### Result

$\bar f(t)=\limsup_nf_{M_n}(t)$，$M_n=2\cdot n!$。由 Spectrum 与 Charge，$\bar f(t)\le\frac{1+\epsilon}r\bar f(t^b)+Ct^\delta$，$b<a<4/1701$，$rb>1$。故 $\bar f(t)\le C(\log(2/t))^{-\nu}$，某个 $\nu>1$。随后 $q_L=o(L\log L)$，接 `Prism.free_of_secant`、`zero_at_critical_all` 和 `free_unique`。

## 进度

目标已无条件证完。`lake build ONModel3D.StatisticalMechanics.FixedCenter.Large.Result` 通过，两条终点定理只用 `propext`、`Classical.choice`、`Quot.sound`。未运行 Comparator。后来 [至少十二个分量的固定中心](moderate.md) 覆盖了 $N\ge12$，$5\le N\le11$ 仍缺数学论证。

| 模块 | 状态 |
| --- | --- |
| Definition | 已编译 |
| Iterate, Recursion | 已编译。由 FrequencyBound、ChargeBound、HasRate、RateBounded 得 `exists_section`，即 $b_L\log L\to0$ |
| Plane, Projection, Response, Window, Angle, Fold | 已证，无剩余假设。合并结论在 `Magnetization.lean`（$N\ge3$ 的场响应与压强幂界）和 `Integration.lean`（$p<2/567$ 的角积分上界） |
| Cylinder | 已证。`rate_of_bounds` 由 Recursion 的四条接口给出中心采样速率 |
| Charge | 已证。`Charge.chargeBound`（$N\ge852$）、`hasRate`、`rateBounded` |
| Spectrum | 已证。`Spectrum.frequencyBound`（$N\ge12$，零磁化） |
| Closure, Result | 已证。`FixedCenter.free_of_zero_of_large` 与 `exists_unique_critical_free_state_of_large`（$N\ge852$） |

## 后续批次

登记时分别写明已达范围。第 49 行对 $N\ge2$ 已证，指数 $1/125$，常数在逆温度紧集上统一，范围是任意 `Covering` 的周期场态及其聚点，见 `exists_field_bound` 与 `exists_cluster_bound`。正场自由态与一般平移不变正场 Gibbs 态同这些聚点的认同尚未形式化。第 50 行对 $N\ge2$ 已证，指数 $3/314$，两温度次序任意，见 `exists_temperature_bound`。第 53 行已证，$N\ge2$，任意有限图，保留矩阵边作用与可见凹势，见 `Sign.variance_le_pair` 与 `variance_le_sphere`。隐去一整个平面的版本是另一条结论。

### 变温幂界

目标是相图第 50 行，$N\ge2$，$K\subset(0,\infty)$ 紧，$\beta,\beta'\in K$ 次序任意，$m_*(\beta)=0$ 时 $m_*(\beta')\le C_K|\beta'-\beta|^{3/314}$。依据 [thermal](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/d2f15a3e53cdcba391420671ad2a771ddcdeace4/research/ising-to-o-n/work/uniform-phase-diagram/arm/thermal.md) (1)–(3)。

* **Diagonal**：arm/diagonal.md (1)，圆周模型的 $D=mm^{\mathsf T}-M$ 在独立点集上满足 $v^{\mathsf T}Dv\ge c\sum_{i\in S}M_{ii}v_i^2$。后续只用于度数为二的新增点。
* **Lift**：arm/lift.md (1)，由 Projection 的平方恒等式把上式传到 $N\ge3$。
* **Radial**：arm/radial.md 与 thermal.md 第一、二节，新增 $N$ 维高斯向量，得 $\operatorname{Var}\sum_eb_es_u\cdot s_v\le Ch^{-2/3}\sum b_e^2$，常数在逆温度紧区间上统一。
* **Circle**：$N=2$ 的正场幂界。取 xy-threshold/field.md 的两场 Gram 向量，沿一条直线望远镜相加，$n\asymp M^{-2}$ 步得到键能差 $\Delta\ge cM^{12}$。与 $\Delta\le Ch^{1/6}\sqrt M$ 合并，$M\le Ch^{1/69}$，强于 $1/125$。
* **Temperature**：$|\sqrt{M_{\beta'}(h)}-\sqrt{M_\beta(h)}|\le Ch^{-5/6}|\beta'-\beta|$，取 $h=|\beta'-\beta|^{6/(5+3\alpha)}$，$\alpha=1/125$ 给 $6\alpha/(5+3\alpha)=3/314$。同时给出第 49 行的紧区间统一常数。

### 单符号投影

目标是相图第 53 行，[sign](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/d2f15a3e53cdcba391420671ad2a771ddcdeace4/research/ising-to-o-n/work/uniform-phase-diagram/center/sign.md) (1)、(2)。$N\ge2$，边作用 $z_i^{\mathsf T}L_{ij}z_j+J_{ij}T_iT_j$，$\|L_{ij}\|\le J_{ij}$，可见势为光滑凹函数，隐藏轴 $T$ 无场。

* **Wick**：四腿矩阵 $D\succeq0$，用实场配对路界在一分量、任意有符号实场的情形。
* **Sign**：令 $t_i=1-|z_i|^2$，隐藏维数为 $d$ 时配分关于 $t$ 的 Laplace 变换为 $\det(\Lambda-J/2)^{-d/2}$，标记路对应 $(2\Lambda-J)^{-1}$ 的矩阵元。由此对 $d=1$ 直接写出条件量和两次分部积分，不必在维数上延拓。随后用平方恒等式和 Projection 的像稠密性。

| 模块 | 状态 |
| --- | --- |
| Diagonal, Lift, Radial, Temperature（含 Circle） | 已证，无剩余假设。合并在 `PowerBound.lean`，$N\ge2$：`exists_energy_variance`、`exists_field_bound`、`exists_cluster_bound`、`exists_temperature_bound` |
| Sign, Wick | 已证，无剩余假设。合并在 `HiddenSign.lean`：`Sign.variance_le_pair` 与 `variance_le_sphere`，$N\ge2$，即 sign.md (1)、(2) |

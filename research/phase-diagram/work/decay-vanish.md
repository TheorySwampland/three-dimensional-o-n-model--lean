# 三分量以上的轴向二点在红外单位下消失

依赖调查，尚无 Lean 证明。目标是第 1 项的 $N\ge3$：对每根轴 $i$，沿所有正整数 $R\to\infty$ 有 $R\,G_{\pi_N}(Re_i)\to0$。

数学依据是题源 `4730c9d` 的 `research/ising-to-o-n/work/`。下文页名都相对这个目录，`NG/` 表示 `non-gaussianity/`。主页是 `NG/summable/vanish.md`。多数来源页只核对了陈述、引用和前提，没有逐行复核证明。行数由已形式化的同类页折算，没有试写，只能当量级用。标“改写”的步骤不在原页中，动手前须先复核。

## 结论

* 没有找到短证。最省的完整链约 **7.7–11.6 万行**，其中约 0.7–1.1 万行与[严格幂次](decay-strict.md)共用。
* 链条不需要额外假设。反设 $\limsup Rg_R>0$ 以后，W 是定理，全部大半径都是二荷纪录。不用快纪录无穷多、$\beta_*=\beta_c$ 或 $N\le4$。
* 推荐的收尾不是 `vanish.md` 的三重对数分割，而是把 `NG/summable/tower.md` 的论证限制到上述反设下。每次跨越只付固定常数，所以 `strip`、`duration`、`group`、`power`、`third`、`charge` 和 `orbit` 的后两节都不需要。
* 建议先证第十一节的 `false_of_crossing`，把第五至十节的输出作为前提隔开。

## 查过的其他路线

| 路线 | 结果 |
| --- | --- |
| `Stiffness/Planar/Growth` 的 XY 证法 | 不能照搬。它的核心 `NonGaussian.Threshold.records_of_vanishing` 建在 `NonGaussian/` 上，绝大多数文件写死 `SpinConfiguration 2`。`HANDOFF.md` 指出首越下界用了 XY 的角关联单调性，一般 $N$ 没有对应。 |
| `stiffness_law`（零磁化时刚度为零） | 与反设相容，无质量自由场的刚度也为零。 |
| `FixedCenter/Large/{Wick,Sign,Plane,Charge}` | 只给单符号的 Wick 比较和虚转角界，没有四荷接触的下界。可作零件。 |
| `NG/summable/four.md`（四阶累积量平方可和）代替绝对可和 | 不够。它只给 $\sum_{J/2\le j\le J}(A/R)^2\le o(J)$，与 $a_4\ge J^{-o(1)}$ 不矛盾。 |
| 不带场的接触界 $(A/R)^2\lesssim D\log R$ | 不够。只给 $\sum a_4(j)^2/j<\infty$，第十一节需要 $1/\sqrt j$。 |
| `NG/summable/interval.md` 代替 `triangle.md` | 不够。费用是 $\log^2$，折半次数只能控到 $o(\log^2J)$。 |
| $N=3,4$ 直接用 `strict.md` | 成立，但快纪录的四阶亏损一项就有 11–18 万行。它若先完成，本页只剩 $N\ge5$，链条不变短。 |

## 记号

$z=s^1+\mathrm is^2$，$X=\sqrt2\,s^1$，$V(f,g)=\langle z_f\bar z_g\rangle$，$V(x)=V(0,x)=\tfrac2NG(x)$，$K(x)=\langle z_0^2\bar z_x^2\rangle$，$g_R=V(Re_1)$，$b_R=K(Re_1)^{1/2}$，$u_j=b_{2^j}/(\sqrt2g_{2^j})\in(0,1]$，$Q_R=[-R,R]^3$。
$$
 S_p(f,g)=V(p,f)V(p,g)-\tfrac12\langle z_p^2\bar z_f\bar z_g\rangle,\qquad
 a_k(h)=\frac{\langle z_0^k\bar z_h^k\rangle}{k!}.
$$
固定环带 $0<\alpha<\beta$ 和大常数 $C_*$。$\mathcal H_R$ 是支在 $\alpha R\le|x|\le\beta R$、$V(0,h)=1$、$0\le h\le C_*/(R^3g_R)$ 的窗，$m(j)=\inf_{h\in\mathcal H_{2^j}}a_4(h)\in(0,1]$。

反设 (H)：$X_n/n^2$ 不趋于零，$X_n=$ `susceptibility ν n`。以下各节都可在任何 `Threshold.BoundaryState β ν`、$N\ge3$ 上陈述，不限于 $\beta_*$。有限图不等式经 `Threshold.periodic_limit`（已有，$N\ge2$，$\beta>0$）从偶周期盒传到态上。自由盒只在 $N\le4$ 可用，不要走自由态。

## 一、反设的直接推论（Frame）

**需证** 1000–1500 行。来源 `NG/plateau/drift.md`「全部充分大的半径可用」，`continuity/ergodic.md`，`NG/elliptic/forecast/gram.md`「两份角度」。

1. $X_n\ge cn^2$。**已有** `Stiffness.quadratic_of_not_tendsto`（只读数列）与 `BoundaryState.scale`。
2. 红外单位的场极限是牛顿高斯场。**已有** `OrderedPhase.exists_gaussian_limit_of_two_le`（$N\ge2$，遍历态），遍历性由 `BoundaryState.pure` 和 `ergodic_of_pure`。`vanishingFourth_of_quadratic`、`VanishingFourth`、`tendsto_fourthCumulant` **只有 $N=2$**，要在原处推广。
3. **输出 P1：** 存在 $a>0$ 使 $|x|\,V(x)\to a$（$|x|\to\infty$，对方向一致）。平滑后用跨空带差分撤去平滑。差分用 `Harmonic.Prediction.estimate` 与 `Estimate.predict`，**已有**，单点空间任意，反射正性由 `Threshold.signed_input`。
4. **输出 P2：** 任意有限个 $R^{-5/2}$ 单位的光滑磁窗，全部混合矩收敛到协方差 $a/|x|$ 的高斯矩。
5. **输出 P3：** $K(x)\ge V(x)^4$，故 (H) 下 $b_R\ge cR^{-2}$。给定平面外坐标后用 `XY.fourier_power_le`（**已有**，取二次幂），再用半径不超过一和 Jensen。这代替 `NG/twoplane/current.md` 与 `ward/peak.md`。

## 二、有限图工具（Graph）

**需证** 5300–8400 行。任意有限零场铁磁图，耦合非负。

1. **平面荷源稳定。** $\langle\exp(\sum x_az_{f_a}+\sum y_b\bar z_{g_b})\rangle\ne0$ 于 $\Re x_a,\Re y_b>0$，$f_a,g_b\ge0$。**已有** `LeeYang.partition_ne_zero`：取轴 $e_1$，横向虚部为 $\Re(x-y)e_2$，条件 $\|q_i\|<\Re h_i$ 恰是右半平面。同号 Rayleigh **已有** `Tilt.rayleigh_causal`（一般 $N$）。系数非负、两组变量的联合稳定和传极限需证 450–750 行。
2. **符号。** $S_p$ 半正定，$S_p(f,g)\ge0$（$f,g\ge0$），及 `NG/traceaxis/exchange.md` (1)。500–900 行。
3. **删行。** $|M(Pz_v)/M(P)-V(v,W)|\le\sqrt{k\,S_W(v,v)}$，$M(P)=\langle Pe^{\bar z_W}\rangle$，$P$ 是 $k$ 枚正标记，$v\ge0$，$S_W(v,v)=V(v,W)^2-\tfrac12\langle z_v^2\bar z_W^2\rangle$。来源 `NG/replica/coefficient.md` (1)。只要 $v\ge0$，可用有理 Pick 函数在正半轴的凹性代替行列式表示（改写）。400–700 行。
4. **根的算术几何平均。** $a_k(q)/a_k(W)\le\lambda^k$，$\lambda=\langle z_0^k\bar z_q\bar z_W^{k-1}\rangle/\langle z_0^k\bar z_W^k\rangle$。来源 `NG/replica/ward.md` (2)。150–250 行。
5. **多桥与实际时间。** $k$ 条指定普通桥的正测度 $\Pi_k$、余下平方半径 $q$、切口与反向拼接，$\int T_x\,d\mu_{ij}=\tfrac12\langle z_iz_j\bar z_x^2\rangle$，同点各桥时间的 Dirichlet 律。来源 `NG/traceaxis/active.md`「普通链的绝对时间」，`NG/reconnect/pin.md` (3)(4)，`NG/tensor/cut.md` (1)，`NG/reconnect/transverse.md` 的二次交替切口。`Predict.openPath`、`openKernel` 只有单桥总权，没有时间。3800–5800 行。

## 三、逐腿界（Leg）

**需证** 5600–8900 行。前两条与[严格幂次](decay-strict.md)第三、四节是同一接口，只做一份。

1. **标签交换。** $\sqrt{C_AC_B}\le\sum_{j\in B}\sqrt{C_{A-i+j}C_{B-j+i}}$ 及同点双抽取。1800–3000 行。也可由第二节第 1 条直接得到，见 `NG/tensor/coarse.md` (1)、`NG/reconnect/exchange.md`，估 900–1400 行。
2. **逐腿界。** $C(P)\le C_n\prod_{\text{普通}}\sqrt{g_{cd_i}}\prod_{\text{双荷}}B(d_i)$，$B(d)=\max_{l\le d}(l/d)^\rho b_l$，$d_i$ 是最近距离。来源 `large-charge/tensorhardy.md` (8)–(10)，`NG/twoplane/envelope.md` (1)。(H) 下辅助距离直接取 $cd_i$。2300–3500 行。
3. **窗与远腿。** 普通窗当单腿，同号远腿 $C(P)\lesssim\prod W_w\prod b_r(r/d_i)^\rho$。来源 `NG/offdiagonal/window.md` (1)(3)，`NG/arrival/remote.md` (1)–(3)。1500–2400 行。

## 四、全部半径合格与张量链（Chain）

**需证** 10700–16800 行。这里绕开 `NG/tensor/` 的十五页原链（原链估 3.5–5 万行）。

1. **三点下界。** 二荷纪录处 $\sum_{u,v}H_{uv}(0)\ge cR^6g_Rb_R$，$H_{uv}(x)=\langle z_x^2\bar z_u\bar z_v\rangle$。即[严格幂次](decay-strict.md)第五节。1500–2600 行。
2. **输出 C1：** 对每个 $\rho'>1$ 存在 $C,R_0$，使一切 $R\ge R_0$、$1\le l\le R$ 有 $b_l\le C(R/l)^{\rho'}b_R$。由 P3，$2<\rho<3$ 时有无穷多个常数为一的纪录。[严格幂次](decay-strict.md)第六节给 $b_{tR}\ge(c/t)b_R$，$c$ 与 $t$ 无关，所以纪录间距有界，再逐档迭代。每次必须回到常数为一的纪录，否则常数循环依赖。1500–2300 行。
3. **一访。** $\langle X_a(u)X_b(v)D_T(x)\rangle\to\alpha\,(a^{\mathsf T}Tb)\,G(u-x)G(v-x)$，$G(x)=1/|x|$，$D_T=(s^{\mathsf T}Ts)/b_R$，$X_a=\sqrt2(a\cdot s)/\sqrt{g_R}$，$\alpha\ge\alpha_0>0$。极限对两腿分别调和，在 $x$ 处只有单极点，用 Liouville（改写）。全空间版 **已有** `Wick/Liouville.eq_zero_of_harmonic_tendsto`，可去奇点需补。900–1500 行。
4. **输出 C2：** 两枚磁腿、任意 $n$ 枚无迹张量（颜色平面可不同）的连通矩等于 $\alpha^n$ 乘各种次序的链之和，且 $2\alpha^2G^2\le K_\infty\le4\alpha^2G^2$，$K_\infty=\lim K(R\,\cdot)/b_R^2$。6800–10400 行，分四步，前三步是改写。
    * 多腿留数引理给出形式 $\sum c_{ij}G(u-x_i)G(v-x_j)$，错误配对的系数由三色二访非负和反射正性夹成零，用 $N\ge3$。
    * 调和性不能定出 $A=F/(\alpha^2G)=1$，$F$ 是链中两枚张量之间的核。例如 $\alpha(Z^2+\kappa ZY)$ 满足低阶各式。
    * `NG/tensor/star.md` (3) 取 $n$ 个尺度分离的点，得小壳极限 $\beta\le2A_0-1$，端点小壳的 Cauchy 不等式（`NG/tensor/endpoint.md`）得 $A_0^2\le\beta$，故 $A_0=1$，再得 $A\equiv1$。需要 `NG/tensor/flag.md` (1) 和 `embedding/association/harmonic-top.md` (3)(4)。
    * 留数算符与 $2\alpha X_{Ta}$ 之差的 $L^2$ 范数为零，对 $n$ 归纳。这代替 `NG/polar/all.md`。

## 五、二荷余核消失（Selector）

**需证** 12500–17000 行。来源 `NG/plateau/selector.md`。

**输出 S：** $K_\infty=G^2$，$\alpha=1/\sqrt2$，所以 $u_{j+1}/u_j\to1$，并且
$$
 \lim_{\epsilon\to0}\limsup_{r\to\infty}\|D(v)-Q_\epsilon(v)\|_{L^2}=0,
$$
$D(v)$ 是张量窗，$Q_\epsilon(v)$ 是平滑磁窗的 Wick 平方。

不能省。`NG/arrival/project.md` (2)、`square.md` (8) 和 `NG/replica/reserve.md` (2) 都用后一式。反射正性加 C2 也推不出它：独立的高斯张量余场与这些不等式相容。

* 上界来自圈的硬命中：`NG/plateau/hit.md` (1)(2)、`tube.md`，用到盒预测的容量公式（第六节第 1 条）和 `NG/nullcone/diagram.md` (1)。4900 行左右。
* 有限图圈表公式 `NG/insert/sample.md` (2) 与 `NG/polar/uniform.md` (2)。3000 行左右。`Stiffness/Spectator` 的闭圈气体或可复用，未核对。
* 下界来自反射内积和二叉树：`NG/plateau/mirror.md` (1)、`prism.md`。改写为对 $k$ 个相距很远的尺度取平均，可免去 `NG/coloring/limit.md` 和 `mirror.md` 的多数归纳，但要补一条嵌套尺度的“胖标记”引理。3800 行左右。
* 组装、$L^2$ 形式和 `NG/plateau/drift.md` (3) 的固定平滑替换。1400 行左右。

## 六、两尺度比较（Far）

**需证** 11100–16800 行。$r=2^i$，$s=2^j$，$W_w=V(0,w)/\sqrt{g_r}$。

1. **强预测。** 盒预测的内积是容量内积，$P_rX_w/W_w$ 在 $L^2$ 中趋于容量预测。来源 `NG/steep/capacity.md` (1)，`NG/arrival/flux.md` (1)。只用二点。3100–5100 行。
2. **输出 F1：** 对每个 $\eta>0$ 存在 $j_0$，使 $j_0\le i\le j$ 时 $u_j\le(1+\eta)u_i$。取外窗 $w$、内窗 $f$ 和 $T_x(w,f)=\langle z_x^2\bar z_w\bar z_f\rangle/(2V(x,w)V(x,f))$。由 $S_x\ge0$ 的半正定，$2T_x(w,f)\ge T_x(w,w)+T_x(f,f)$，左边平均趋于 $u_i$，右边是 $u_j+u_i$（改写）。600–900 行。
3. **双远腿。** $r\to\infty$、$s/r\to\infty$、$u_j/u_i\to\theta$ 时，对内尺度光滑窗 $f,g$ 和外尺度光滑非负窗 $w,w'$，$\langle z_fz_g\bar z_w\bar z_{w'}\rangle/(2W_wW_{w'})\to\theta\int f\int g$。来源 `NG/arrival/{project,square,cluster,together,ratio}.md`。`Predict.abs_pairing_sub_overlap_le`、`overlap_mem`、`Predict/Bound.covariance_le` **已有**（一般 $N$）。6800–9800 行。
4. **输出 F2：** 存在 $c_0>0$、$j_0$，使 $j_0\le a<b$ 且 $u_b\le u_a/2$ 时，对内尺度的一个固定光滑形状概率 $p_a$，支在 $Q_{2^a/1000}$，有 $S_{p_a}(w_b-w_a,w_b-w_a)+V(p_a,w_b-w_a)^2\ge c_0$。$w_j=-\Delta_{\rm lat}[\chi(\cdot/2^j)]$。来源 `NG/summable/loss.md` (3)。600–1000 行。

## 七、体积窗亏损绝对可和（Volume）

**需证** 7300–11200 行。不用 (H)，也不用第三至六节，可以先做。

1. **格点谱锥** $E\ge c|p|_\infty$，`ward/flux/cone.md` (1)。800–1500 行。
2. **输出 V1：** $\sum_j2^{5j}(\Delta^2V)(2^je_1)<\infty$，及离开原点的界。`NG/summable/laplacian.md` (1)。2500–3500 行。
3. **输出 V2：** 固定光滑非负紧支 $\varphi$，$R=2^j$，$f=R^{-5/2}\varphi(\cdot/R)$，则 $\sum_jD_j<\infty$，$D_j=\langle X_f^2\rangle^2-\tfrac13\langle X_f^4\rangle$。发散时得到非零的 $-2$ 次齐次四点分布，两次 Laplace 后支在对角，再证它为零。来源 `NG/summable/{average,expose,double,star,window}.md`。4000–6200 行。宜用测试函数上的多线性型，不用流形上的分布。

## 八、同一切口的三角求和（Triangle）

**需证** 7400–11300 行。依赖第二、七节，不用 (H)。来源 `NG/summable/triangle.md` (1)。

**输出 T：** 存在 $\mu_j\ge0$，$\sum\mu_j<\infty$，$C,j_0$，使任意 $j_0\le a<b$ 和支在 $Q_{2^a/1000}$ 的概率 $p$ 有
$$
 S_p(w_b-w_a,w_b-w_a)+V(p,w_b-w_a)^2\le C\,m\log\Bigl(2+b-a+\frac1m\Bigr),\qquad m=\sum_{j=a}^{b-1}\mu_j .
$$

1. **单步。** $S_p(X_j,X_j)+V(p,X_j)^2\le C\mu_j$，$X_j=w_{j+1}-w_j$。`NG/arrival/side.md` (5)、`NG/plateau/{seamfield,edgeplane,spread}.md`。2500–3800 行。
2. **通量。** 横向零动量的正矩阵对半径单调，`NG/reconnect/{prefix,flux}.md`。1300–2000 行。
3. **全方向反射。** `NG/arrival/hilbert.md` (1)，引用 `triple`、`front`、`planar`、`turn`、`maximum` 各一小段。2500–3900 行。
4. **上三角引理。** 每个切口的平方和至多 $B^2$，则 $\|T\|\le CB\sqrt{\log(2+n)}$，连同 Gram–Schmidt 组装。1100–1600 行。引理和切口分拆已逐步核对。

## 九、四荷接触（Contact）

**需证** 9300–14600 行。依赖第二节，其余独立，不用 (H)。来源 `NG/summable/contact.md` (1)。

**输出 K：** 对每个 $c,C>0$ 存在 $C'$，使 $R\ge2$、$0\le f\le CR^{-5/2}$、$\operatorname{supp}f\subset Q_{CR}$、$B\subset\{f\ge cR^{-5/2}\}$ 时
$$
 \Bigl(\frac1{24R}\sum_{i\in B}\langle z_i^4\bar z_f^4\rangle\Bigr)^2\le C'\sqrt{\log(2R)}\,\bigl(\langle X_f^2\rangle^2-\tfrac13\langle X_f^4\rangle\bigr).
$$

1. **中心标记。** `NG/plateau/score.md` (1) 的后两行与 (4)。1300–1900 行。
2. **两点消去。** `NG/paint/contact.md`，一条桥的情形，用 $N\ge3$。1000–1600 行。
3. **带场的二点与三种质量。** `NG/plateau/row.md` (1)(2)，`NG/plateau/tilted.md` (1)(2)(3)(5)。2700–4000 行。
4. **亲和度。** $\int(\sqrt{R_t}-1)^2d\Pi_1\le\tfrac12t^2D$，`NG/plateau/affinity.md` (2)，用 `dimer-hit/color-wick.md` (4)(7) 和槽数极限。`Stiffness/Predict` 的同类有限下降只有一份外场，可借结构。3500–5700 行。
5. **合并。** 取 $t^2/2=\sqrt{\log2R}$。850–1400 行。

## 十、反向跨越（Backward）

**需证** 6300–9000 行。依赖第二至六节。来源 `NG/reconnect/backward.md` (2)(3)，只做 $s/r\to\infty$ 一支。

**输出 B：** 存在 $\delta>0$、$M,j_0$、$C$，使 $j_0\le i$、$i+M\le j$、$|u_j/u_i-1|\le\delta$ 时 $m(j)\ge m(i)/C$。

1. **固定阶矩。** 把双远端的有界读数传回矩，`NG/arrival/mixed.md` (2)–(4) 与 `NG/insert/phase.md`。3500–5000 行。
2. **平均双标记。** $\sum_i\pi_i\bigl|M(Pz_i^2)/(c_r\,M(P))-1\bigr|\to0$，对 $k$ 固定的正标记表 $P$ 一致，$\pi$ 是内尺度光滑概率，单位见 `NG/replica/reserve.md` (1)。900–1300 行。
3. **交错。** `NG/positive/orbit.md` (1) 与 `NG/reconnect/relation.md` (2)。600–900 行。
4. **删点。** 逐阶积分第一条臂的时间，删去过长的点，再用第二节第 4 条。1300–1800 行。

与 `vanish.md` 自己的跨越相比，后者也要第 1、2 条，另需 5400–8000 行，而本节第 3、4 条只有约 2000–2700 行。

## 十一、合并（Combine）

**需证** 500–800 行。第一部分是纯实数列，下面的陈述已通过类型检查，证明未写。

```lean
theorem false_of_crossing {u m D μ : ℕ → ℝ} (hu : ∀ j, 0 < u j ∧ u j ≤ 1) (hm : ∀ j, 0 < m j)
    (adjacent : Tendsto (fun j => u (j+1) / u j) atTop (𝓝 1))
    (upper : ∀ η > 0, ∃ j₀, ∀ i ≥ j₀, ∀ j ≥ i, u j ≤ (1+η) * u i)
    (hμ : ∀ j, 0 ≤ μ j) (sμ : Summable μ)
    (halving : ∃ c > 0, ∃ j₀, ∀ a ≥ j₀, ∀ b > a, u b ≤ u a / 2 →
      c ≤ Real.log (2+(b-a:ℕ)) * ∑ j ∈ Finset.Ico a b, μ j)
    (cross : ∃ δ > 0, ∃ M j₀ : ℕ, ∃ C > 0, ∀ i ≥ j₀, ∀ j ≥ i+M,
      |u j / u i - 1| ≤ δ → m i ≤ C * m j)
    (hD : ∀ j, 0 ≤ D j) (sD : Summable D)
    (contact : ∃ C, ∀ j ≥ 1, m j ^ 2 ≤ C * Real.sqrt j * D j) : False
```

1. 取 $\eta\le\delta/10$，从大的 $t_0$ 起，$t_{k+1}$ 为首个 $j>t_k$ 使 $u_j\le(1-\eta)u_{t_k}$。`adjacent` 给 $u_{t_{k+1}}\ge(1-2\eta)u_{t_k}$ 和 $t_{k+1}-t_k\to\infty$。`upper` 给段内 $u_j\le(1+\eta)u_{t_k}$。
2. `cross` 每段只付一次 $C$。距段首不足 $M$ 的目标从上一段首出发。所以 $t_k\le j<t_{k+1}$ 时 $m(j)\ge c\,C^{-k}$。若只有有限次下降，$m$ 有正下界，第 4 步更直接。
3. 取 $q$ 使 $(1-\eta)^q\le\tfrac12$。各段 $[t_{ql},t_{q(l+1)})$ 不交，`halving` 给 $\sum_l1/\log(2+t_{q(l+1)})<\infty$。各项递减，故 $k=o(\log t_k)$。
4. 于是 $m(j)\ge j^{-1/8}$ 于充分大的 $j$，而 `contact` 给 $\sum m(j)^2/\sqrt j<\infty$，矛盾。

接口的来源：`adjacent` 是 S，`upper` 是 F1，`halving` 是 F2 加 T（$c_0\le Cm\log(2+n+1/m)$ 推出 $m\ge c/\log(2+n)$），`cross` 是 B，$D$ 是 V2。`contact` 由 K 得到：取 $\varphi$ 在足够大的盒上不小于一，$B$ 为正比例小盒，则 $f\ge cR^{-1/2}\tau_ih$ 对一切 $i\in B$、$h\in\mathcal H_R$ 成立，$|B|\asymp R^3$。

最后由 $X_n/n^2\to0$ 和 `spinTwoPoint_decay`（**已有**，一般 $N$）得到每根轴的 $o(1/R)$。证明与 `Stiffness.axial_decay` 相同，后者只写了 $N=2$，应抽出一般引理。

## 拆分

| 模块 | 输出 | 依赖 | 行数 |
| --- | --- | --- | --- |
| Frame, Combine | P1–P3，最终定理 | 各节输出 | 1500–2300 |
| Graph | 第二节 | 无 | 5300–8400 |
| Leg | 第三节 | Graph 第 1 条 | 5600–8900 |
| Chain | C1，C2 | Frame，Graph，Leg | 10700–16800 |
| Selector | S | Chain，Far 第 1 条 | 12500–17000 |
| Far | F1，F2，双远腿 | Selector，Volume 第 1 条 | 11100–16800 |
| Volume | V1，V2 | Graph 第 1、2 条 | 7300–11200 |
| Triangle | T | Graph，Volume | 7400–11300 |
| Contact | K | Graph | 9300–14600 |
| Backward | B | Far，Leg，Graph | 6300–9000 |

关键路径是 Graph、Leg、Chain、Selector、Far、Backward、Combine，约 5.3–7.9 万行。Volume、Triangle、Contact 可以并行，在 Combine 才汇合。Combine 的实数列引理和 Frame 可立即动手。

## 原稿的缺口与隐藏假设

* **分量数。** `NG/arrival/ratio.md` 沿用的 `NG/saturation/dust/{metric,point,plateau}.md` 写明 $N=3,4$，一般 $N$ 只由 `NG/arrival/hard.md` 一句话转引。第六节第 2 条绕开了它们。
* **W。** `tensor`、`selector`、`square`、`reserve`、`backward` 都以 W 为前提。(H) 下它由 P2 供给，形式化时应把 P2 写成接口，不写成假设。
* **C2 的第三步。** 多点的 `star` 不等式要把磁源放在张量附近，两者没有分面，收敛须改由平滑张量的 $L^p$ 界得到。原稿没有这一段。退路是 `NG/tensor/edge.md` (2) 加 `color.md` (5)，多 800–1500 行。
* **嵌套尺度。** `prism.md` 只处理一个尺度，第五节的“胖标记”引理是新的。不成立时退回 `mirror.md` 的原归纳，多约 1500 行，并恢复 `coloring/limit.md`。
* **双远腿的平移不变。** `ratio.md` 对两外点分居内区两侧的情形写得很简，`square.md` (5) 的锥管论证只写“逐字适用”，都要重写。带号窗要求所有正窗对得到同一个 $\theta$，只证上界不够。
* **固定阶矩的推广。** `reserve.md` (2) 对一般无迹矩阵和复延拓只有口头说明，等于重做一遍 `mixed.md`。
* **谱锥。** `ward/flux/cone.md` 开头只写 XY 或 Ising。证明依赖的 `chart.md` 看来只用反射正性、平移和 `Prediction.estimate` 型的界，一般 $N$ 应成立，未逐行核对。Lean 的 `Law.light_cone` 是连续极限版，不能代用。
* **转引证明而非结论。** `hilbert.md` (2) 借用 `front.md` 的证明，后者的窗有额外间隙，须重写。`score.md` 的比根论证没有处理重根和零多项式。

没有发现循环引用。没有一步被确认为错误，但上面第三、四条是真正需要先补数学的地方。

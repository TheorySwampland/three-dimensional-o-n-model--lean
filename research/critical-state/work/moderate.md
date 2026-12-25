# 至少十二个分量的固定中心

目标是对所有 $N\ge12$ 证明 `IsFreeBoundaryState β (isotropicState N β)`（$\beta>0$，$m_*(\beta)=0$）和临界温度处的 `∃! ν, IsFreeBoundaryState (criticalBeta N) ν`。Lean 放在 `ONModel3D/StatisticalMechanics/FixedCenter/Moderate/`，公共定义在 `Definition.lean`，各部分之间的接口在 `Statement.lean`。

数学依据是题源 `d12c2c9` 的 `research/phase-diagram/work/center/`：`deficit` 的参数和指数，`triangular`、`defer`、`sequence` 的顺序揭示与线性项，`probe` 的二值探针，`easy` 的联合场路径，`exchange` 的平面交换。只取幂 $q=23$（允许范围是 $q>68/3$，十二个分量只要求 $q<24$），所以各处的对数和任意小幂损失都能吸收。

与原稿不同的三处如下，结论不变。

* **悬挂点。** 每个格点自旋 $\sigma_x$ 接一个悬挂自旋 $\tau_x$，键强为一。场 $hX$ 与易平面项 $s(X^2+W^2)$ 只加在 $\tau$ 上。因为 $\int e^{\sigma\cdot\tau}d\tau$ 与单位向量 $\sigma$ 无关，$h=s=0$ 时 $\sigma$ 的律正是原模型。记录是 $\tau_x$ 在平面 $(X,W)$ 外的投影 $z$，给定 $\sigma_x$ 后它的密度有正上下界。这样记录等于图中另一些点的精确坐标，顺序分部可直接用，不需要高斯噪声、部分记录的转动试验和椭圆正则性。
* **一次扫描。** 只用一轮，辅助源取真实场。预测磁化不小于阈值的点当场以概率 $p$ 抽取，其余点留到最后全部读取。
* **交换平面。** 仍用原稿两份单平面偏移律之间的有序耦合，但不取输运中点。以第一平面的偏移律为底，只在另一平面的半径会被放大超过固定倍数的少量点上，换成各平面半径都有正下界的独立值。这些点数由相对熵支付，因此不需要中点及其 Jacobian 定理。

## 记号

$a=X$ 是场轴，$b=W$，$c=Y$ 是平面外任一轴，$T$ 是边长 $2^{k+2}$ 的偶环面，$V=|T|$。
$$
 H_{s,h}=\beta\sum\sigma_x\cdot\sigma_{x'}+\sum_x\sigma_x\cdot\tau_x+\sum_x\bigl(hX(\tau_x)+s(X^2+W^2)(\tau_x)\bigr).
$$
$M=\mu X(\tau_0)$，$A=\mu(X^2-W^2)(\tau_0)$，$D=\mu(X^2+W^2-2Y^2)(\tau_0)$，$Q=\sum_xY(\tau_x)^2$，$B=hM\operatorname{Var}(Q)/V$。给定一组悬挂点的外投影后的均值记作 $\langle\cdot\rangle$，Lean 中是 `look`。

## 一、初等比较（Compare）

由 $X^2+W^2=1-\sum_{c}c^2$，单点二次项是常数减外坐标平方之和。所以 $W$ 是空轴，`LeeYang.Admits` 的条件成立，外投影被精确给定时用惩罚 $-B|z-z_0|^2$、$B\to\infty$ 逼近，结论保持。

1. $f,g\ge0$ 时 $|\operatorname{Cov}(X_f,X_g)|\le\mu W_fW_g$，$Y$ 同理，给定记录时也成立。在 $(X,Y)$ 平面内任取单位方向同样成立。
2. $h\sum_y\mu W(v)W(\tau_y)=\mu X(v)$。因此 $\operatorname{Var}\sum_xX(\tau_x)\le VM/h$。
3. $\mu W(\sigma_x)W(\tau_y)\ge c\,\mu W(\sigma_x)W(\sigma_y)$：给定 $\sigma$ 后 $\langle W(\tau_y)\rangle=W(\sigma_y)\varphi$，$\varphi\ge c$ 只读 $|W(\sigma_y)|$ 与其他坐标，再用 $W$ 符号的非负二点。于是 $\sum_y\mu W(\sigma_x)W(\sigma_y)\le C/h$，从而 $\operatorname{Var}\sum_xX(\sigma_x)\le CV/h$。对只读 $W$ 以外坐标的光滑函数 $f$，由 `Sign.variance_le_pair`（隐轴 $W$，权取一）得 $\operatorname{Var}\sum_xf(\sigma_x)\le C\|\nabla f\|_\infty^2V/h$。
4. $M^4\le A\le D\le M^2+2\mu(W^2-Y^2)$，$\mu Y^2\le\mu W^2$，$M\ge ch$。
5. **两个方差缺口。** 对未读的点 $v$，置 $x=\langle X\rangle$，$y=\langle Y\rangle$，$d=\langle XY\rangle$，$Z=\langle W^2-Y^2\rangle+2y^2$。由第 1 条的二阶主子式和 $\langle X^2-W^2\rangle\ge0$，$(d-xy)^2\le x^2(\langle W^2\rangle-\langle Y^2\rangle+y^2)$，故 $d^2\le2x^2Z$，$0\le Z\le2$。
6. 对未读的悬挂点，$|\langle X(\tau_x)\rangle-c_1\langle X(\sigma_x)\rangle|\le C(h+s)$，$Y$ 同理，$c_1>0$ 只依赖 $N$。

## 二、边差的高斯支配（Domination）

目标 `Domination`。对任意共同正单点权 $w$、任意边表 $g$，
$$
 \log\mathbb E_w\exp\sum_{e=xx'}g_e\bigl(F(\sigma_x)-F(\sigma_{x'})\bigr)\le C\sum_eg_e^2,
$$
$F$ 是一个坐标，或 $F(s)=\int e^{s\cdot t}\nu(dt)$，$\nu$ 是球面上质量不超过一的正测度。常数与 $\nu$、$w$、$k$ 无关。

置 $\Psi_z(g)=e^{z\cdot g-|z|^2/2}$，在标准高斯空间中 $\langle\Psi_z,\Psi_w\rangle=e^{z\cdot w}$。令 $\psi_x=\Psi_{\sqrt\beta x}$，$K(x,y)=e^{\beta x\cdot y}$，
$$
 m_x=\int\Psi_{\sqrt\beta x+t/\sqrt\beta}\,\nu(dt),\qquad \alpha_x=m_x-F(x)\psi_x.
$$
则 $\langle m_x,\psi_y\rangle=F(y)K(x,y)$，$\langle\alpha_x,\psi_y\rangle=(F(y)-F(x))K(x,y)=-\langle\psi_x,\alpha_y\rangle$，$|\langle\alpha_x,\alpha_y\rangle|\le CK(x,y)$。坐标函数用 $m_x=\partial_z\Psi$，也可直接用现有的平移证明。取 $\varphi_b(x)=\psi_x+\tfrac b2\alpha_x$，
$$
 \langle\varphi_b(x),\varphi_{-b}(y)\rangle=K\bigl[1+b(F(y)-F(x))\bigr]-\tfrac{b^2}4\langle\alpha_x,\alpha_y\rangle,\qquad
 \langle\varphi_b(x),\varphi_b(y)\rangle=K+\tfrac{b^2}4\langle\alpha_x,\alpha_y\rangle .
$$
第一式在 $|b|\le b_0$ 时不小于 $e^{b(F(y)-F(x))-Cb^2}K$，第二式不大于 $e^{Cb^2}K$。每条边乘 $e^{-Cb^2}$ 归一后，允许三类边：斜的 $(b,-b)$、对称的 $(b,b)$、零。沿一对平行半整面反射，Cauchy 给 $\Phi(t)^2\le\Phi(t_1)\Phi(t_2)$，跨缝边变成对称类。取值限于有限集，在使 $\Phi$ 最大的表中取斜边最少者。若有斜边，过它反射，两份反射表仍最大而斜边数的平均严格变小，矛盾。最大表只有对称边和零，逐点不超过零表。$|b|>b_0$ 的边直接用 $|F|$ 有界支付 $Cb^2$。

## 三、稀疏记录的信息量（Record）

目标 `PredictionBound`、`TailBound`、`AnisotropyBound`。每个悬挂点独立以概率 $p$ 入选，记录 $\mathcal R$ 为入选集 $S$ 和 $z_S$。相对外投影先验，入选点的读数密度给定 $\sigma$ 时是
$$
 f_z(\sigma)=c\int e^{\sigma\cdot\tau+hX(\tau)+s|\tau_{XW}|^2}\,d\varphi/\text{归一},\qquad f_z=f^0_z+O(h+s),
$$
$f^0_z$ 是 `density z` 的常数倍，属于第二节的函数类，且只读 $W$ 以外的坐标（$X^2+W^2$ 由外坐标给出）。

1. **适应的读集。** $R(\sigma)\subseteq S$ 只由已读的投影决定时，$\langle F\rangle_{R}$ 是 $\langle F\rangle_S$ 对较小 $\sigma$ 代数的条件期望，所以凸函数的均值不增。以下只须对 $R=S$ 证明，尾概率先分成下面两项再各用一次矩不等式。
2. **块平均。** $R=2^i\le2^{k+2}$，$F_{x,R}$ 是以 $x$ 为角的边长 $R$ 的块平均。$\sum_xw_x(F_x-F_{x,R})$ 可写成平方和不超过 $CR^2|w|^2$ 的边表。$F_{x,R}-F_{x,2^{k+2}}$ 逐次加倍，边表平方和不超过 $C/R$。全图平均的方差用第一节第 3 条，至多 $C/(hV)$。因此 $\log\mu e^{z(F_{x,R}-\bar F)}\le Cz^2/R$。
3. **探针。** 另加二值组 $B$，条件均值 $\sqrt\kappa F_x(\sigma_x)$，$\kappa=c/R^2$。无条件律下对块内差 $v$ 有 $\log\mathbb Ee^{v\cdot(B-\mathbb EB)}\le C|w|^2$，熵变分给
$$
 V^{-1}\sum_x\mathbb E|\widehat F_x-\widehat F_{x,R}|^2\le CR^2\,I(\mathcal R;B)/V .
$$
4. **互信息。** 按链式法则逐个读数展开。每个读数的条件相对熵由密度平方差控制，条件均值的平方增益用条件 Jensen 放大到看全部记录，得到
$$
 I(\mathcal R;B)\le CV u\bigl(\mathcal E(u+\kappa)+(h+s)^2\bigr),
$$
$u$ 是旧记录的总强度（$p$ 加已有二值组的 $\lambda_j^2$ 之和），$\mathcal E$ 是函数族中预测误差 $\mathbb E|\widehat F_x-\mu F_x|^2$ 的上界，对任意有限个二值组同时成立。
5. **归纳。** 若对所有这类记录 $\mathcal E(u)\le C(u^e+a)$，取 $R\asymp u^{-1/(3-2e)}$ 得同一式，指数换成 $1/(3-2e)$，$a=C/(hV)$。从 $e=0$ 出发得 $1/3,3/7,7/15,15/31,\dots\uparrow1/2$。
6. **尾。** 取 $R\asymp r^{-2}\log(2/p)$。第 3、4 条给 $\mathbb E|\widehat X_x-\widehat X_{x,R}|^2\le CpR^{2-2e}$，用 Chebyshev。另一项用条件 Jensen 后的次高斯尾和零频方差。
7. **易平面内的各向异性。** 把 $s|\tau_{XW}|^2$ 写成强度 $2s$ 的高斯记录 $g_x$ 的指数平均。给定 $g$ 后作用各向同性，实场都在 $(X,W)$ 平面，$Y$ 是空轴，故 $\operatorname{Var}(W(\tau_0)\mid g)\le\mathbb E[Y(\tau_0)^2\mid g]$，从而 $\mu(W^2-Y^2)\le\mathbb E|\mathbb E[W(\tau_0)\mid g]|^2$。右端先换成 $c_1W(\sigma_0)$，误差平方 $C(s+h^2)$。高斯记录对原律的平均相对熵至多 $sV$，所以块内差至多 $CsR^2$，取 $R\asymp s^{-1/3}$，得 $C(s^{1/3}+h^2)+C/(hV)$。

## 四、一次扫描（Sweep）

目标 `SweepBound`。给定全部外投影后，平面 $(X,W)$ 是同向场圆周图，$m_v=\langle X_v\rangle$，$M_{vw}=\langle X_vX_w-W_vW_w\rangle$，$mm^{\mathsf T}-M\succeq0$，$M_{vw}\ge0$，$M_{vv}\ge m_v^4$，见 `Large/Plane`。

**顺序分部。** 把所有外坐标排成一列，每个坐标 $\kappa=(v,c)$ 配一个函数 $w_\kappa$，只读以前的坐标、抽样的随机数和自己，对自己紧支光滑，对过去只须有界可测。置
$$
 g^\kappa_v=\partial_\kappa w_\kappa+w_\kappa\sum_jJ_{vj}z_{j,c}-2s_vz_\kappa w_\kappa,\quad
 g^\kappa_j=-J_{vj}w_\kappa z_\kappa\ (j\ne v),\quad
 R_\kappa=h_vz_\kappa w_\kappa-m\cdot g^\kappa=-\rho^{-1}\partial_\kappa(\rho m_vw_\kappa).
$$
则
$$
 \mathbb E\Bigl(\sum_\kappa R_\kappa\Bigr)^2\ge\mathbb E\sum_{\kappa=(v,c)}\bigl[M_{vv}(\partial_\kappa w_\kappa)^2+h_vm_vw_\kappa^2\bigr],
$$
左边等于右边加上 $2s_vM_{vv}w_\kappa^2$、$\sum_{i<j}J_{ij}M_{ij}|w_i-w_j|^2$ 与 $g^{\mathsf T}(mm^{\mathsf T}-M)g$ 三类非负项。先后两个坐标的交叉项只在较晚的坐标上分部，见 `triangular.md` (1)。所用两条分部恒等式是
$\mathbb E\phi R_\kappa=\mathbb E m_vw_\kappa\partial_\kappa\phi$ 和
$\mathbb E\phi(q_\kappa m_x-\sum_yM_{xy}g^\kappa_y)=\mathbb E M_{vx}w_\kappa\partial_\kappa\phi$，$q_\kappa=h_vz_\kappa w_\kappa$。

**揭示次序。** 第一轮按次序访问悬挂点。到点 $i$ 时已有历史 $\mathcal H$，$x_i=\langle X(\tau_i)\rangle$，$d_i=\langle XY(\tau_i)\rangle$。若 $x_i\ge l$ 就作决定，抛概率 $p$ 的币 $I_i$，成功才读 $z_i$（先读 $Y$，再读其余外坐标）。若 $x_i<l$ 就留待。第一轮后把留待的点依次读完，最后依次读其余全部外坐标。估计量
$$
 F_i=2c_iY_i+\frac{I_i}p(Y_i^2-2c_iY_i),\quad c_i=d_i/x_i\quad(\text{已决定}),\qquad F_i=Y_i^2\quad(\text{留待}).
$$
给定全表时 $\mathbb E\sum F_i=Q$，所以 $\operatorname{Var}Q\le\operatorname{Var}\sum F_i$。对每个固定的币的结果，零均值的 $Q-\mathbb EQ$ 本身可由 $\sum_\kappa R_\kappa$ 在平方平均中逼近，系数只用到自己那一步为止的币：从最后一个坐标倒推，逐次解一维方程，因为 $\rho m_v$ 在内部光滑且严格正。于是 $\operatorname{Var}Q=\mathbb E[\sum_iF_i\cdot\sum_\kappa R_\kappa]$ 可由下面的配对与平方不等式估计。

**配对。** 未来各项先换成 $Y_j^2$，导数只作用在当前项。以 $b(y)$、$M(y)$、$q(y)$ 记再给定 $Y_i=y$ 后的 $m$、$M_{ii}$ 和条件密度。

* 成功读取：$\mathbb E F R_i=2\int b q\,w\,[pc_i+(y-c_i)]dy$，$\int bq(y-c_i)dy=0$。第一部分用质量项，费用 $pc_i^2x_i/h$。第二部分减去 $w(0)$，用 $M(y)$ 项。
* 未成功：线性项 $2c_iY_i$ 在最后补齐时付 $c_i^2\mathbb E m_i/h=c_i^2x_i/h=d_i^2/(hx_i)$。
* 留待：$2Y_i$，质量项付 $\mathbb E m_i/h=x_i/h$。
* 系数界 $|c_i|\le1$ 与 $p\le1$ 使其余常数项不超过 $C/p$。

**悬挂点的单点界。** 用 $r^2=1-y^2$，$q(y)\asymp r^{N-3}$，$b(y)\asymp r^2x_i$，$M(y)\ge b(y)^4\ge cr^8x_i^4$。第二式：给定 $\sigma_i$ 与 $Y(\tau_i)=y$ 后，$\tau_i$ 的其余坐标是半径 $r$ 的球面。先给定 $\sigma_i$、$\tau_i$ 的 $|X|$ 和其他坐标，对 $X(\tau_i)$ 的符号求和得 $\varepsilon\sinh(rAB)\cosh(hrB)+\cosh(rAB)\sinh(hrB)$，$A=|X(\sigma_i)|$，$B$ 是单位球面上的 $|X|$，$\varepsilon$ 是 $X(\sigma_i)$ 的符号，给定其余资料其均值非负。所以分子与 $r^2(\langle X(\sigma_i)\rangle+h)$ 双向可比，常数与 $y$ 无关。于是
$$
 \Bigl|\int(y-c)bq(w-w(0))dy\Bigr|\le\frac{C}{x_i}\Bigl(\int M(y)w'^2q\,dy\Bigr)^{1/2},
$$
因为 $\int_0^1r^{N-3+2}\bigl(\int_0^yr^{-8-(N-3)}\bigr)^{1/2}dy<\infty$ 对 $N\ge4$ 成立（指数按 $\alpha=(N-3)/2$，$\int(1-y)^{\alpha+1-(\alpha+3)/2}dy$）。合并得每个访问点的费用是 `cost h p l x d`。

## 五、方差（Variance）

目标 `VarianceBound`。$u^{23}=hM$，$u^2\le4M$，$s\le u^{19}$，$u\le u_0$。取 $t=Mu^8$，$p=h/t=u^{15}/M^2$，$l=t^{1/3}$，$e=15/31$。小 $u$ 时 $h,s\le p\le1/2$，$h+s\ll M$，$l\ll M$。由第四节和 $d^2\le2x^2Z$，
$$
 B\le CM\,\mathbb E\bigl[\mathbf1_{x\ge l}(t x^{-2}+xZ+t)+\mathbf1_{x<l}x\bigr]
$$
（对访问点取平均）。`TailBound` 给 $P_0=\Pr(x<M/2)\le CpM^{-6+4e}\log^2(2/p)+\epsilon$。

* $\mathbf1_{x\ge l}tx^{-2}$ 与 $\mathbf1_{x<l}x$ 合计至多 $C(tM^{-2}+t^{1/3}P_0)$。
* $\mathbb EZ\le C(p^e+s^{1/3}+h^2)+\epsilon$，用 `PredictionBound` 与 `AnisotropyBound`。
* 取 $L=2M+p^{1/12}$，$\mathbb E xZ\le L\,\mathbb EZ+2\Pr(x>L)\le C[L(p^e+s^{1/3}+h^2)+pL^{-6+4e}\log^2(2/p)]+\epsilon$。

以 $M=u^a$，$1\le a\le2$ 计，各项乘 $M$ 后的幂是 $8$、$17.66-4.74a$、$2a+(15-2a)e$、$2a+19/3$、$a+(15-2a)(1/12+e)$、$a+(15-2a)\cdot0.66$，都不小于八，除第一项外都有余量。$M>u$ 时含 $M^2$ 的项至多多出 $(M/u)^2$。所以 $B\le Cu^8(1+(M/u)^2)+\epsilon$。

## 六、压强（Pressure）

目标 `PressureBound`，输入 `VarianceBound`、`AnisotropyBound` 和第一节。

1. **小场。** $V^{-1}\log\mu_{0,0}e^{h\sum X(\tau)}\le$ 原模型场强 $2h$ 的压强增量加 $Ch^2$。由已有的 $h^{126/125}$ 界（`Response.exists_factor_bound`）和压强凸性，对每个固定 $h$，充分大的 $k$ 有 $M\le Ch^{1/125}$。
2. **$s=0$。** $A=1-N\mu Y^2$，$h|A'|\le N\sqrt B$（协方差 Cauchy 与 $\operatorname{Var}\sum X\le VM/h$）。记 $u(h)=(hM(h))^{1/23}$。$M\le u^2$ 处 $A\le M^2\le u^4$。从最后一次 $M\le u^2$ 处或固定的极小 $h_{00}$ 处起积分，$M$ 与 $u$ 不减，$\int_0^h(u^4+u^3M)dh'/h'\le C(u(h)^4+u(h)^3M(h))$。与 $M^4\le A$ 合并，$A\le C(hM)^{4/23}$，对 $h\in[h_0,1]$ 一致，$k\ge k(h_0)$。
3. **固定场，增大 $s$。** 给定小 $u$，$\delta=u^{23}$，$s\le c_0u^{19}$。取 $h_1\le u^{21}$ 为使 $h_1M(0,h_1)=\delta$ 的值，若 $u^{21}M(0,u^{21})\le\delta$ 则取 $h_1=u^{21}$。$\partial_sP=\mu(X^2+W^2)=2/N+(N-2)D/N$，$|\partial_sD|\le CB/(h_1M)$，$|\partial_s(h_1M)|\le C\sqrt B$。$M^4\le D$ 使 $(M/u)^2\le1+D/u^4$，所以在 $M\ge u^2/2$、$h_1M\ge\delta/2$ 处 $\partial_sD\le C\delta^{-1}(u^8+u^4D+\epsilon)$，Gronwall 给 $D\le Cu^4$。第一种取法下 $h_1M$ 的总改变至多 $Cc_0\delta$，始终不小于 $\delta/2$。第二种取法下 $M\le u^2$ 处直接用 $D\le M^2+C(s^{1/3}+h^2)+\epsilon$，$M>u^2$ 处从最后一次离开起用同一不等式。
4. $P(s,0)\le P(s,h_1)\le P(0,0)+\delta+2s/N+Csu^4$。取 $u=(s/c_0)^{1/19}$，超出量至多 $Cs^{23/19}$。
5. **回到格点自旋。** 给定 $\sigma$，$\mathbb E|\tau_{XW}|^2=2/N+c_2(|\sigma_{XW}|^2-2/N)$，$c_2>0$，Jensen 给出对 $\sigma$ 的同一界。

## 七、交换（Exchange）

目标 `ExchangeBound`。有限图，度数有界，无场。对平面 $l$ 记 $x_{il}$ 为半径平方，$F(v)$ 是键强 $J\sqrt{v_iv_j}$ 的零场 XY 对数配分，$a(v,g)$ 是虚转角表 $g$ 的对数增量（`log localRatio`）。

1. **表的性质（Table）。** $0\le a(v,tg)\le Ct^2|I|$，$a(v,2g)\ge4a(v,g)$，$a$ 对每个 $v_i$ 不减，$F$ 上模，$|F(v)-F(v')|\le C_R\sum|v_i-v'_i|$（$v,v'\in[0,R]^I$）。单调性归结为两份副本的 $\cos(\nabla\varphi_1+\mathrm ig)-\cos\nabla\varphi_2$ 期望非负。令 $\varphi_{1,2}=\alpha\pm\beta$，把 $g$ 平分给 $\alpha,\beta$，它变成 $-2\bigl(\int\sin(\nabla\alpha+\mathrm ig/2)\prod\cos(\cdots)\bigr)^2$，括号内是纯虚数。流展开的系数非负，Hölder 给
$$
 a(x,g)\le\tfrac1pa(v,pg)+\tfrac1pF(v)+\tfrac1{p'}F(x^{p'}v^{1-p'})-F(x)\qquad(v>0).
$$
2. **有序耦合（Coupling）。** $\lambda_l\propto e^{a(x_l,tg)}\mu$，$D_t=D(\lambda_l\Vert\mu)\le Ct^2|I|$。对 $l\ne1$，$\lambda_1$ 与 $\lambda_l$ 在给定 $d=x_1+x_l$ 和其他坐标后边缘相同。这时 $v=x_l$ 的零偏移密度 $e^{F(v)+F(d-v)}$ 对数上模，$\lambda_1$ 给它乘 $v$ 的递减函数，$\lambda_l$ 乘递增函数，故可逐点耦合使 $x_l\le x'_l$。称 $x'_{il}>Kx_{il}$ 的点为坏点。零偏移的单点条件密度在 $[0,d_i]$ 上双向可比于均匀，坏点要求两份倾斜之一在零点附近一段上至少改变 $K$ 的固定比例，而该段的质量至多是 $C/K$ 乘这一步的条件相对熵。链式法则给 $\mathbb E\#\{\text{坏点}\}\le\delta D_t$，$K=K(N,D,\delta)$。Lean 中写成不等式 `transfer`：若对一切 $x\le y$ 有 $\Psi(y)\le\Phi(x)+\Lambda\#\{i:Kx_i<y_i\}$，则 $\lambda_l\Psi(x_l)\le\lambda_1\Phi(x_l)+\Lambda\delta D_t$。
3. **合并。** 写 $p=q^2$，$u=2^jpt$，
$$
 \Phi_l(x)=\max_S\bigl[q\,a(x^{S},ug/q)-C\sum_ix_i-\Lambda_1|S|\bigr],\qquad \Psi_l(y)=p4^ja(y,tg)-C\sum_iy_i,
$$
$x^S$ 是在 $S$ 上换成 $c_0$ 的表。取 $S$ 为坏点集，第 1 条的 Hölder 给出 `transfer` 的前提。对底律 $\lambda_1$ 的样本取 $S=\bigcup_lS_l$，$w$ 在 $S$ 外等于 $x$，在 $S$ 上是独立的安全值，各平面半径平方不小于 $c_0$。对任意函数 $f$，以 $\varepsilon$ 抛币，由密度比有界、Jensen 和 Gibbs 变分，
$$
 \log\mu e^f\ge\lambda_1\bigl[f(w)-|S|(C+\log(1/\varepsilon))\bigr]-D_t-|I|\log\tfrac1{1-\varepsilon}.
$$
取 $\varepsilon=\eta/2$，$f=\sum_la(x_l,ug)$，再用一次 Hölder，$a(w_l,ug)\ge q\,a(x_l^{S_l},ug/q)-C|S|$。于是
$$
 \log\mu e^{\sum_la(x_l,ug)}\ge\sum_l\lambda_1\Phi_l(x_l)-D_t-\eta|I|\ge p4^j\sum_l\lambda_la(x_l,tg)-C\sum_l(\lambda_l-\lambda_1)\sum_ix_{il}-C\log(2/\eta)D_t-\eta|I| .
$$
$\lambda_la(x_l,tg)\ge\log\mu e^{a(x_l,tg)}$，中间一项由各向异性前提至多 $C\eta|I|$，再用 $t^2\le\eta$ 吸收 $D_t$。

## 八、回到自由盒（Closure）

1. 边长为 $2^j$ 倍数的棱柱可用边长 $2^j$ 的盒铺满，换边只改 $O(\text{表面积})$，故 `PressureBound` 对 $\mathbb Z_n\times\mathbb Z_M^2$（先 $n\to\infty$ 后 $M\to\infty$）成立。
2. 单平面偏移 $t$ 的倾斜律相对熵至多 $Ct^2V$，熵变分取 $s=t^{38/23}$，平面各向异性至多 $Ct^{8/23}$。
3. `ExchangeBound` 取 $\eta=Ct^{8/23}$，左端是 `prismGain`。右端六个平面同时偏移的增量由荷合并（`Large/Charge`）在时间长度趋于无穷后至多为单平面的 `rate`。取 $p=1.01$，$b=0.17$，$t^b\le2^jpt\le2t^b$，得 `RateStep`，$\rho=p/6<b$，$\delta=8/23-2b-$。
4. 由 $\rho<b$ 迭代得 $s\,\bar f(e^{-s})\to0$，接 `Cylinder.rate_of_section` 和 `Prism.free_of_secant`。

## 进度

目标已无条件证完。`lake build +ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Result:olean` 通过，两条终点定理只用 `propext`、`Classical.choice`、`Quot.sound`。原有文件均未改动，$N\le4$ 与 $N\ge852$ 的定理继续可用。未运行 Comparator。$5\le N\le11$ 仍缺数学论证。

| 模块 | 结论 |
| --- | --- |
| Definition, Statement | 悬挂点模型，各部分之间的接口 |
| Compare | 空轴比较、旋转恒等式、零频方差、两个方差缺口、悬挂点与格点自旋的比较 |
| Domination | `domination`，任意边表的高斯支配，块平均的边表 |
| Record | `predictionBound`、`tailBound`，适应读集的塔式 |
| Anisotropy | `anisotropyBound` |
| Site, Sweep | 悬挂点的单点界，`sweepBound` |
| Variance | `varianceBound` |
| Pressure | `pressureBound` |
| Coupling, Exchange | `transfer`、`exchangeBound` |
| Closure | `rateStep`、`free_of_bounds` |
| Result | `free_of_zero_of_moderate`、`exists_unique_critical_free_state_of_moderate`（$N\ge12$） |

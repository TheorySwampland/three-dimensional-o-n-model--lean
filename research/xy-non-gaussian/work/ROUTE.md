# 磁链到锥势的形式化路线

**推导草稿，未经 Lean 核对。** 目标是 [Long.Stage.ConeEstimate](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Long/Stage/Result.lean)。原稿经一粒子空间与对易子得到磁链。本页改用路径时间、带源多项式的稳定性和反射正性，不构造 Fock 空间。

## 记号

在一个共同极限列上，$G$ 为普通二点，$K$ 为二荷二点，$D=\cos2\theta$ 按二荷轴值定标，$T$ 为普通桥的定标时间。对源窗 $a$ 置 $A_a(x)=\int a\,G(\cdot-x)$。

* $B_x(a,b)$：从 $a$ 到 $b$ 的桥在 $x$ 的一次标记。
* $N_l(a;x_1,\dots,x_l;b)$：按路径次序的 $l$ 次标记。
* 腿 $L=(b;\psi)$：从 $b$ 出发、在 $\psi$ 标记一次、终止于 $x$，质量 $m_L(x)=\int\psi(y)B_y(b,x)\,dy$。于是 $B_x(a,L)=N_2(a;x,\psi;b)$，$B_x(L,L')=N_3(b;\psi,x,\psi';b')$。

## 全格

1. **复合腿的半负性。** 窗 $b$ 归一，$\psi\ge0$，$s\ge0$。$\langle e^{hZ_b+p\bar Z_b+sU_\psi}\rangle$ 在 $\Re h,\Re p>0$ 稳定，对 $x$ 处负源求一、二阶导数得 $\Re(P_2/P_1)\ge0$。极限中 $P_1=P_0L$，$P_2=P_0Q$，
   $$L=hA_b+2sp\,m,\qquad Q=h^2B_x(b,b)+4shp\,N_2(b;x,\psi;b)+4s^2p^2N_3(b;\psi,x,\psi;b)+sK .$$
   取纯虚的 $h,p$ 使 $L=0$ 再放大，得 $B_x$ 在 $\{b,(b;\psi)\}$ 上于 $m=0$ 时非正。
2. **局部时速。** 取半径相差悬殊的若干壳 $\varphi_{r_i}$，按 $I_r=\int\varphi_rG$ 归一，$c_b(x)$ 为终于 $x$ 的桥在这些壳中的平均时间，$\mu_b$ 为以 $x$ 为标记时同侧的平均时间。交换两枚近标记的名字得 $N_3(b;\varphi_i,x,\varphi_j;b)\simeq N_3(b;x,\varphi_i,\varphi_j;b)$（$r_i\ll r_j$），故二阶量不小于 $\mu_b^2$。与第 1 步比较得 $\mu_b=c_b$，向量 $\overline L-c_bb$ 为零向量，再由次序对称知 $c_b$ 与 $b$ 无关。记此常数为 $\alpha$，则 $N_2(a;x,\varphi_r/I_r;b)\to\alpha B_x(a,b)$。
3. **反射。** 上半空间的实窗 $f$，$w=f+\theta f$，$W$ 在上侧。对 $(D_W-c)e^{\tau X_f}$ 用反射正性，取 $c$ 消去 $\tau^4$ 项，令 $\tau\to\infty$，得 $E_{w\to w}[T(W)T(\theta W)]\ge0$，$f$ 可带号。让 $W$ 贴近镜面并用第 2 步，$B_x(w,w)\ge0$，$x$ 在镜面上。
4. **一次标记的分解。** 第 3 步与普通腿的半负性给对称窗上的秩一。由旋转不变把 $a,b,x$ 转到同一格面，$B_x(a,b)=\alpha A_a(x)A_b(x)$。
5. 于是 $a-m_a\kappa$ 是零向量，$N_2(a;x,y;b)=\alpha^2A_a(x)G(x-y)A_b(y)$，各阶由归纳得到。

## 到达后的图

$w$ 为活动点，$h$ 为终点密度，$\Lambda(x)$ 为一次标记对局部端点的系数。全格的各阶 $N_l$ 已由上节给出。

1. **停后小集。** 递推只需余路在 $x$ 处的时间乘以前缀 $\gamma$ 使 $x$ 处局部读数损失的比例，不需任意适应集。由配分函数的超模性，删去 $\gamma$ 的损失不超过各 $z\in\gamma$ 的过点质量之和，
   $$F_q(a,b)-F_{q-\gamma}(a,b)\le\sum_{z\in\gamma}V_z(a,b),$$
   而过点质量不超过常数倍的时间。于是损失比例不超过 $C\sum_{z\in\gamma}b(|x-z|)$，$b$ 为二荷幅度。用一点换腿比较 $w\to z\to u\to x\to\kappa$ 的三标记读数，得总量 $C_\eta s^3b_s^2+C\eta^c$，先令 $s\to\infty$ 再令 $\eta\to0$。定标差、$s^3b_s^2\to0$ 及反向次序均待核对。
2. **换端。** 在前缀后的图上用普通腿的半负性，$N_j(w;x_1,\dots,x_j;b)=\Lambda_j(x_1,\dots,x_j)G(x_j-b)$。
3. **控制远端。** 同一不等式给出从局部窗 $b$ 出发的前缀，其以 $x$ 处时间计的远端权 $B_x(u,w)$ 不超过 $C\,h(x)\,(B_x(u,\kappa)+F_{ux})$。对局部端点为零的前缀事件，在远端 $w$ 下也为零。因此有时间标记时，终点附近的平均时间仍为 $\alpha$，$\Lambda_j=\alpha\Lambda_{j-1}G$。
4. **$\Lambda=\alpha h$。** 令 $\widehat Z$ 为终点附近多个壳的平均时间。以 $h$ 计的一、二、三阶矩均为 $\Lambda/\alpha$，所以 $E[(\widehat Z-1)^2Z_r]\to0$。在首次到达终点小胞处用同号三角式，$E[Z_r\mid\cdot]\ge1/2$。两者给 $E[(\widehat Z-1)^2]\to0$。

## 锥势

$U=\alpha G$，$\Phi(t)=\int_{B_t}U$，有 $(l/t)^2\le\Phi(l)/\Phi(t)\le1$。带势核 $U_v$ 由桥的 $e^{-T(v)}$ 给出，非负，对 $v\le V$ 有 $U_v=U_V+U_V(V-v)U_v$。到达后的读数为
$$H_f(0)-\int U_v(0,y)v(y)H_f(y)\,dy .$$
只需 $H_f$ 有界且 Lipschitz，以及首个标记落在 $|y|\ge t$ 的质量至多 $C_\xi r^{-\xi}\sqrt{\Phi(r)/\Phi(t)}$。

在 $|x|\le l$ 处取常速率 $\lambda=B^4/\Phi(D)$，$D=Bl$，步核 $\lambda U_\lambda$ 给出各向同性独立增量，$\sum_{n\ge1}(\lambda U_\lambda)^n=\lambda U$。

* 停留步数由 $\lambda\Phi$ 控制，大步概率至多 $C/(\lambda\Phi(t))$。
* 一维对称步的首次最大位置给 $p_k p_{n-k}$ 之和为一，故 $p_n\asymp n^{-1/2}$。再用同向相关，从高度 $l$ 起避开上侧 $n$ 步的概率至多 $C\sqrt{\lambda\Phi(l)/n}$。
* 用 $1-\cos$ 停止，出球落点超过 $t$ 的概率至多 $C\log B\sqrt{\Phi(l)\Phi(D)}/\Phi(t)$。

以落点的实际半径重启，用已有的 [Cone.Restart](../../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Long/Cone/Restart.lean)。

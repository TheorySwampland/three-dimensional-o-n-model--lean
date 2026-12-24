# 齐次外场的选态与响应

目标是 [Definition](../../../ONModel3D/StatisticalMechanics/ExternalField/Definition.lean) 的 `SelectsPhases` 与 [HomogeneousField](../../../ONModel3D/Definition/HomogeneousField.lean) 的 `HasPowerBounds`，合成 `selection_and_response`。题面来自公开仓 `constructive-qft-comparator` 的 `e769ab6dff60597937133870caa45190b661c19d`，声明指纹 `dee2c5099711eeeb`。两份定义与题面除导入路径外逐字相同。

以下 $N\ge2$，$\beta>0$，$h>0$，$e\ne a$ 为坐标轴，外场沿 $e$，$P$ 为去掉 $a$ 分量的投影，$d$ 为图距离。一般方向由内部旋转得到。

## 路线

固定正场的唯一性直接在全部 $N\ge2$ 上证明，不分 $N=2$ 与 $N\ge3$，也不用两个隐藏坐标的振幅比较。所需有限体积输入只有一条，即 [LeeYang/Interaction](../../../ONModel3D/StatisticalMechanics/LeeYang/Interaction.lean) 已有的结论：键耦合非负、场在 $a^\perp$ 中取任意实向量、另加罚项 $-A_{ij}(\sigma_i^j)^2$（$A\ge0$，$j\ne a$）时，任意两坐标的协方差绝对值不超过 $a$ 分量的二点。

1. **指数衰减。** 自由区域 $\Lambda$，场 $w$、罚项 $A$，设 $w^e_i-2A_{ie}\ge\kappa>0$。在 $(e,a)$ 平面以权 $f$ 作局部转动，$K(i,j)=\langle\sigma_i^a\sigma_j^a\rangle$ 满足
   $$\sum_i f_i(w_i^e-2A_{ie})K(i,j)\le f_j+\beta\sum_{uv}|f_u-f_v|\,(K(u,j)+K(v,j)).$$
   取 $f_i=e^{\lambda d(i,j)}$，$6\beta(e^\lambda-1)\le\kappa/2$，得 $K(i,j)\le(2/\kappa)e^{-\lambda d(i,j)}$。
2. **平方读数。** 对称差分 $e^{ts}+e^{-ts}-2=t^2s^2+O(t^4)$ 把 $\operatorname{Cov}(s^2,Y)$ 控制为 $O(\delta/t+t^2)$，其中 $\delta$ 是邻近场下 $\operatorname{Cov}(s,Y)$ 的上界。取 $t=\sqrt\delta$，用两次。
3. **稀疏分解。** 窗因子 $F_x=\exp\sum_{i,j\ne a}(z_{ij}\sigma_{x+i}^j-\ell_{ij}(\sigma_{x+i}^j)^2)$，$|z|,\ell\le r\le h/16$。沿参数积分得窗距 $m\to\infty$ 时 $\log\langle\prod_{x\in T}F_x\rangle\le\sum_{x\in T}(\log\langle F_x\rangle+\delta_m)$，$\delta_m\to0$，对区域和 $T$ 一致。
4. **自由极限。** 往区域加一个格点 $z$，先把 $z$ 处的场升到 $M=e^{\lambda d/4}$，再以 $e$ 代替 $\sigma_z$，最后撤去邻点的附加场。$\log\langle F\rangle$ 的总改变指数小，故沿全体有限区域收敛，极限 $p$ 平移协变。
5. **上侧压强比较。** 任给外部条件 $\sigma$ 与子集 $A'\subseteq A$，对 $\prod_{x\in A'}(1+sF_x)$ 用 Jensen 与边界代价 $e^{O(L^2)}$，展开乘积后逐项用第 3 步，得 $\sum_{x\in A}(\langle F_x\rangle_{\Lambda,\sigma}-e^p)_+\le\varepsilon|A|$。
6. **取等。** 对平移不变的场 Gibbs 态 $\mu$，第 5 步给出 $\mu(F)\le e^p$。取 $z=tg$、$\ell=t^2/2$，$g$ 为标准高斯，则 $\mathbb E_g\exp(tg\cdot p-t^2|p|^2/2)=1$，故差 $\Phi(t,g)=e^p-\mu(F)$ 的均值为零，只在 $|tg|>r$ 时可能为负。从而
   $$L(e^{y\cdot p})=e^{-|y|^2/2t^2}\,\mathbb E_g[\Phi(t,g)e^{y\cdot g/t}]\longrightarrow0\qquad(t\downarrow0,\ y\text{ 小}),$$
   两份 $P\sigma$ 的联合律相同。由上侧界和均值相等得 $L^1$ 收敛，故结论也适用于受 $\mu$ 控制的场 Gibbs 分量。
7. **恢复符号。** 以正边界 Ising 核替换 $a$ 分量的符号，合成律仍是平移不变的场 Gibbs 态。大盒内整体转动和 Jensen 给出其磁化平行于 $e$，故正边界高度几乎处处为零，符号唯一。于是 $P\sigma$ 的律决定整个场 Gibbs 态。
8. **撤场。** 场 Gibbs 图对 $(\beta,e,h)$ 闭。压强比较给出 $e\cdot M\ge m_*(\beta)$，结合 $m_*$ 连续与零场分类得联合连续性。

## 接口

| 目录 | 结论 | 状态 |
| --- | --- | --- |
| `Model`、`Statement` | 有限区域、窗因子及各接口的叙述 | 已核 |
| `Decay/` | `hasDecay`，第 1 步 | 待证 |
| `Mixed/` | `HasDecay → HasMixedDecay → HasDecoupling`，第 2、3 步 | 待证 |
| `Limit/` | `HasMixedDecay → HasLimitGain`，第 4 步 | 待证 |
| `Upper/` | `HasDecoupling → IsLimitGain → IsUpper`，第 5 步 | 待证 |
| `Separation/` | 高斯平均，第 6 步 | 待证 |
| `Kernel/` | 场 Gibbs 更新、闭图、旋转、平移、自由与周期盒 | 待证 |
| `Recovery/` | 第 7 步，磁化方向与下界 | 待证 |
| `Removal/` | 零场分类、联合撤场、幂次界 | 待证 |
| `Result` | `selection_and_response` | 待证 |

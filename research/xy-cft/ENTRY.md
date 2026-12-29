# 三维 XY 临界场与二荷场

[数学来源](input/README.md) · [进度与复用入口](work/STATE.md) · [XY 临界场形式化路线图](formalization.md)

## 目标

三维最近邻零场铁磁 XY 在自由磁化率阈值 $\beta_\chi$ 的全格自由态。先取热力学极限。全格距非零弱极限、共形性、$\beta_\chi=\beta_{\rm ord}$ 都保留原来的成立条件。下列四题中，只有第一题假设非零全弱极限。

以本页四条主线为交付范围。保留在途证明、已有定理和当前分工。各题链接固定到[精简前的题面版本](https://github.com/ACACIA0047/constructive-qft--comparator/blob/b2fb48224d7bbe2c862bb1995bd13ae85070efce/QFTModel/ONModel3D/README.zh.md)，保留的声明沿用同一完整类型。备选题与[旧版顺序](https://github.com/TheorySwampland/three-dimensional-o-n-model--lean/blob/b1597d8328dd3aa835fd36fb8706f01aa97dc75d/research/xy-cft/ENTRY.md)仅供查阅。旧批次中归并的结论按需作为同题步骤，工具引理按实际依赖实现，不逐条交付。

## 交付顺序

| 顺序 | 固定声明 | 类型指纹 |
| --- | --- | --- |
| 1 | [`IntegerCharge.Exponent.Fusion.Harmonic.Strict.local_square_of_full_limit`](https://github.com/ACACIA0047/constructive-qft--comparator/blob/b2fb48224d7bbe2c862bb1995bd13ae85070efce/QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Fusion/Harmonic/Strict/Challenge.lean#L38) | `40068388aa9e07bd` |
| 2 | [`IntegerCharge.Growth.pointwise_two_point_lower_bound`](https://github.com/ACACIA0047/constructive-qft--comparator/blob/b2fb48224d7bbe2c862bb1995bd13ae85070efce/QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Growth/Challenge.lean#L39) | `d81e259fc09dc3b6` |
| 3 | [`IntegerCharge.Exponent.charge_two_power_growth`](https://github.com/ACACIA0047/constructive-qft--comparator/blob/b2fb48224d7bbe2c862bb1995bd13ae85070efce/QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Challenge.lean#L38) | `f9eb6125357c6dfd` |
| 4 | [`IntegerCharge.Exponent.Fusion.Harmonic.Companion.exists_joint_harmonic_limit`](https://github.com/ACACIA0047/constructive-qft--comparator/blob/b2fb48224d7bbe2c862bb1995bd13ae85070efce/QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Fusion/Harmonic/Companion/Challenge.lean#L16) | `9eb01f3ed62fa0b5` |

命名空间前缀为 `QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar`。主要落点为 [IntegerCharge](../../ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/)。

1. **识别局域平方。** 继续已有的[强融合](input/README.md#强融合)与中介向量证明，接[格点二次谐波](input/README.md#格点二次谐波)。固定同一个全弱磁极限，要求 $1<2\Delta<D_2<3/2$，两种谐波的轴向正规变化、融合核和重叠涂抹的联合极限共用场与单位。格点二次谐波的极限是该磁场的可测局域平方。无需另加剪切、共形、柱曲率或匹配条件。保留已证的非严格指数与中间定理。
2. **逐点磁关联。** [逐点下幂](input/README.md#逐点估计与角流)要求所有 $x$ 同时满足 $G(x)\ge c(1+\lVert x\rVert_\infty)^{-3/2+\delta}$。按证明所需复用有限图有号源和盒和。前缀最大、指定半径及指定格点的量词分开。
3. **二荷磁化率。** [全部大半径的幂下界](input/README.md#二荷盒和的加强)和同一批好二进尺度上的轴向幂次与四阶亏损必须同时保留。较弱的对数增长估计只在证明需要时处理。
4. **共用一条子列。** [自旋与二次谐波](input/README.md#同列重构)各取自己的轴向单位，取同一份四实分量律。保留指定正下密度集内任一严格增列的再抽取，以及存在一条复返列的结论。不能把不同结论中的正下密度集当成有非空交集。

## 已验收

前五批八条已完成。聚点判据和两条首零点判据仍需验证实际格点条件。二荷指数的已验收上界是 $D_2\le3/2$。闭合条件定理时不要把共同前提记成已证。

[`charge_two_power_bound`](https://github.com/ACACIA0047/constructive-qft--comparator/blob/b2fb48224d7bbe2c862bb1995bd13ae85070efce/QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Growth/Challenge.lean#L14) · [`box_and_bubble_growth`](https://github.com/ACACIA0047/constructive-qft--comparator/blob/b2fb48224d7bbe2c862bb1995bd13ae85070efce/QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Growth/Challenge.lean#L22) · [`scaling_of_full_limit`](https://github.com/ACACIA0047/constructive-qft--comparator/blob/b2fb48224d7bbe2c862bb1995bd13ae85070efce/QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Challenge.lean#L30) · [`strict_dimension_and_collisions`](https://github.com/ACACIA0047/constructive-qft--comparator/blob/b2fb48224d7bbe2c862bb1995bd13ae85070efce/QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Collision/Challenge.lean#L15) · [`full_limit_iff`](https://github.com/ACACIA0047/constructive-qft--comparator/blob/b2fb48224d7bbe2c862bb1995bd13ae85070efce/QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Challenge.lean#L15) · [`full_limit_iff_local_convergence`](https://github.com/ACACIA0047/constructive-qft--comparator/blob/b2fb48224d7bbe2c862bb1995bd13ae85070efce/QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Challenge.lean#L14) · [`conformal_limit_iff_inversion_test`](https://github.com/ACACIA0047/constructive-qft--comparator/blob/b2fb48224d7bbe2c862bb1995bd13ae85070efce/QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/FirstZero/Challenge.lean#L26) · [`charge_two_exponent`](https://github.com/ACACIA0047/constructive-qft--comparator/blob/b2fb48224d7bbe2c862bb1995bd13ae85070efce/QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Exponent/Challenge.lean#L15)

## 独立备选

以下十条另行选题，不列入本轮交付。每条的量词与前提以对应声明为准。

| 物理问题 | 备选题面 |
| --- | --- |
| 临界响应 | [`Response.strict_response_bounds`](https://github.com/ACACIA0047/constructive-qft--comparator/blob/b2fb48224d7bbe2c862bb1995bd13ae85070efce/QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/Response/Challenge.lean#L14) |
| 局部测量 | [`Scaling.Inversion.Overlap.local_separation`](https://github.com/ACACIA0047/constructive-qft--comparator/blob/b2fb48224d7bbe2c862bb1995bd13ae85070efce/QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/Scaling/Inversion/Overlap/Challenge.lean#L15) |
| Ward 恒等式 | [`Current.Canonical.canonical_bond_current`](https://github.com/ACACIA0047/constructive-qft--comparator/blob/b2fb48224d7bbe2c862bb1995bd13ae85070efce/QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/Current/Canonical/Challenge.lean#L16) |
| 流关联 | [`Current.current_lower_density`](https://github.com/ACACIA0047/constructive-qft--comparator/blob/b2fb48224d7bbe2c862bb1995bd13ae85070efce/QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/Current/Challenge.lean#L89) |
| 磁质量与流质量 | [`Current.spectral_edge_of_bounded_twist`](https://github.com/ACACIA0047/constructive-qft--comparator/blob/b2fb48224d7bbe2c862bb1995bd13ae85070efce/QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/Current/Challenge.lean#L60) |
| 应力 | [`Stress.conformal_stress_of_four_point`](https://github.com/ACACIA0047/constructive-qft--comparator/blob/b2fb48224d7bbe2c862bb1995bd13ae85070efce/QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Challenge.lean#L16) |
| 应力 | [`Stress.Fixed.fixed_lattice_stress_of_recovery`](https://github.com/ACACIA0047/constructive-qft--comparator/blob/b2fb48224d7bbe2c862bb1995bd13ae85070efce/QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/Stress/Fixed/Challenge.lean#L38) |
| 荷谱 | [`IntegerCharge.Radial.strict_charge_convexity`](https://github.com/ACACIA0047/constructive-qft--comparator/blob/b2fb48224d7bbe2c862bb1995bd13ae85070efce/QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Radial/Challenge.lean#L43) |
| 格点谐波 | [`IntegerCharge.Radial.Character.lattice_charge_fields`](https://github.com/ACACIA0047/constructive-qft--comparator/blob/b2fb48224d7bbe2c862bb1995bd13ae85070efce/QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Radial/Character/Challenge.lean#L17) |
| 大荷能量 | [`IntegerCharge.Radial.LargeCharge.radial_pressure_law`](https://github.com/ACACIA0047/constructive-qft--comparator/blob/b2fb48224d7bbe2c862bb1995bd13ae85070efce/QFTModel/ONModel3D/QuantumFieldTheory/SpinField/Planar/IntegerCharge/Radial/LargeCharge/Challenge.lean#L29) |

## 接续

优先复用[现有非高斯子列](../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Result.lean)、[任意格距列的抽取](../../ONModel3D/QuantumFieldTheory/SpinField/NonGaussian/Mesh/)、[联合重构](../../ONModel3D/QuantumFieldTheory/SpinField/Critical/)及[已证的 XY 幂次界](../../ONModel3D/StatisticalMechanics/PhaseDiagram/Decay/Planar/Result.lean)。旧盒单位直接乘格点和，转换到 $S_a$ 时计入 $a^3$。

主要目录用于分工。保留原场、原单位和原有定理，按需复用或调整相关共享实现。同一文件协调写入，公共引理由一处提供。先检索本机声明、固定依赖和适用的公共 Lean 库，再分配相互独立的步骤。进度、缺口和版本记入[证明记录](work/STATE.md)。

## 验收

映射共用定义时只按工程布局调整导入前缀。解答不导入待证声明。按依赖顺序做原生增量检查，再核受影响的下游。每个交付对照上表完整类型，检查模块来源、导入链、未登记的证明洞和公理，仅用三标准公理。区分条件推论、已证特例与完整结论。

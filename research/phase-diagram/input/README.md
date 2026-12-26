# Phase diagram and ordered phases

Both targets use the definitions from statement revision `d3cdaee229583306ac75e770a8e69e985bf5b0c7`. Only the local import prefix changes from `QFTModel.ONModel3D` to `ONModel3D`. The declarations keep their original namespaces.

## Phase diagram

In `QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram` with `Filter` and `MeasureTheory` open.

```lean
theorem phase_diagram (N : ℕ+) :
    0 < criticalBeta N ∧
    ContinuousOn (spontaneousMagnetization N) (Set.Ioi 0) ∧
    ∀ β : ℝ, 0 < β →
      spontaneousMagnetization N β ∈ Set.Icc (0 : ℝ) 1 ∧
      (0 < spontaneousMagnetization N β ↔ criticalBeta N < β) ∧
      ∃ phase : MagnetizationSphere N β → ProbabilityMeasure (SpinConfiguration N),
        ClassifiesPhases β phase
```

## Infrared limit

In `QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase` with `Filter` and `MeasureTheory` open.

```lean
theorem goldstone_limit (N : ℕ+) (β : ℝ) (hβ : 0 < β)
    (ν : ProbabilityMeasure (SpinConfiguration N)) (hν : IsErgodicGibbsState β ν)
    (m : ℝ) (hm : 0 < m) (e : Spin N) (hmag : magnetization ν = m • e.val) :
    ∃ (α : ℝ) (μ : FieldLaw N) (F : Scale → SpinConfiguration N → Field N),
      0 < α ∧ m ^ 2 ≤ β * α ∧ β * α ≤ 1 ∧
      (∀ R, IsFluctuation (m • e.val) R (F R)) ∧
      HasFieldLimit atTop (fun R => ν.map (F R)) μ ∧ IsTransverseFreeField e α μ
```

## Research arguments

* [Classification](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/5b5c1ac47d93a8a1a18bf74b27b8a52b5a928f60/research/ising-to-o-n/work/continuity/sphere.md), [purity](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/5b5c1ac47d93a8a1a18bf74b27b8a52b5a928f60/research/ising-to-o-n/work/continuity/glue.md) and [the ordering threshold](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/5b5c1ac47d93a8a1a18bf74b27b8a52b5a928f60/research/ising-to-o-n/work/continuity/boundary.md). Check the full interval separately from continuity.
* The XY case uses [mixed currents](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/35142982ef9579f2f5eab3128d9a2bb873519fcb/research/ising-to-o-n/work/continuity/current.md), [reversal in the ordered phase](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/35142982ef9579f2f5eab3128d9a2bb873519fcb/research/ising-to-o-n/work/continuity/order.md), [reflection of spin components](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/35142982ef9579f2f5eab3128d9a2bb873519fcb/research/ising-to-o-n/work/continuity/mirror.md) and [phase classification](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/35142982ef9579f2f5eab3128d9a2bb873519fcb/research/ising-to-o-n/work/continuity/state.md). The [formal reduction](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/PlanarClassification.lean) identifies equality of the mean bond energies as the remaining condition.
* [Fluctuations in each ergodic state](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/5b5c1ac47d93a8a1a18bf74b27b8a52b5a928f60/research/ising-to-o-n/work/continuity/ergodic.md), [the transverse limit](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/5b5c1ac47d93a8a1a18bf74b27b8a52b5a928f60/research/ising-to-o-n/work/continuity/transverse.md) and [the strict amplitude comparison](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/5b5c1ac47d93a8a1a18bf74b27b8a52b5a928f60/research/ising-to-o-n/work/embedding/association/gap.md). The scale and the limiting law must work for all vector tests.

## Divergent susceptibility

The [two targets](https://github.com/ACACIA0047/constructive-qft-comparator/blob/d7900fd1958b3d4e070c0109214d3c14e6edbad5/QFTModel/ONModel3D/StatisticalMechanics/Susceptibility/Challenge.lean) at `d7900fd1958b3d4e070c0109214d3c14e6edbad5` share the [divergence set](https://github.com/ACACIA0047/constructive-qft-comparator/blob/d7900fd1958b3d4e070c0109214d3c14e6edbad5/QFTModel/ONModel3D/StatisticalMechanics/Susceptibility/Definition.lean). Both concern the entire set. The two threshold temperatures need not be identified.

* [Axial product](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/cdbd3115d4f283893add5b335764997d08ba96d9/research/phase-diagram/work/response/annulus.md#L3-L11). Use the existing [periodic limit](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/ContinuousDiagram.lean#L74-L81), [common stationary kernel](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/Threshold/Boundary.lean#L38-L42) and [divergence criterion](../../../ONModel3D/StatisticalMechanics/PhaseDiagram/Threshold/Endpoint.lean#L44-L53). Keep the box and axis at the same radius.
* [Pressure and dual energy](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/cdbd3115d4f283893add5b335764997d08ba96d9/research/phase-diagram/work/neutrality/sum.md#L3-L17). Use the [pressure convention](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/cdbd3115d4f283893add5b335764997d08ba96d9/research/ising-to-o-n/work/continuity/density-energy.md#L7-L19), the [zero-pressure interval](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/cdbd3115d4f283893add5b335764997d08ba96d9/research/ising-to-o-n/work/continuity/charge-mass.md#L17-L27) and the [conjugate estimate](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/cdbd3115d4f283893add5b335764997d08ba96d9/research/phase-diagram/work/neutrality/sum.md#L68-L79). The [existing prism gain](../../../ONModel3D/StatisticalMechanics/FixedCenter/Large/Definition.lean#L129-L137) includes a factor $2/\mu^2$ relative to the per-site gain. Compare [the fixed-width limit](../../../ONModel3D/StatisticalMechanics/FixedCenter/Large/Charge/Rate.lean#L30-L36) away from zero and keep the untwisted case explicit.
* [Third target](https://github.com/ACACIA0047/constructive-qft-comparator/blob/fd7c94095bdfe7dd17932d291e017d3c8d2db0ed/QFTModel/ONModel3D/StatisticalMechanics/Susceptibility/Challenge.lean#L30-L44), `fd7c9409`. The [field estimate](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/512ab839e5b620aab884133405877134445e3099/research/phase-diagram/work/response/scale.md#L3-L35) uses $h^2\sum |x|^2T_h(x)/6$ with $h$ in the exponent. Reuse [positive-field selection](../../../ONModel3D/StatisticalMechanics/ExternalField/Result.lean#L78-L84). For $N=2$, use the [XY bound](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/a5df0edfe75ed40558cb9475623755a47555a4bd/research/phase-diagram/work/secondaxis/window.md#L29-L45) and the [comparison at fixed field and frequency](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/a5df0edfe75ed40558cb9475623755a47555a4bd/research/phase-diagram/work/secondaxis/window.md#L102-L115) to cover all $\beta\ge\beta_\chi$. For $N\ge3$ keep the compact temperature range.
* For the [fourth target](https://github.com/ACACIA0047/constructive-qft-comparator/blob/54bf7118cb76c07767a9ada456e698078f1c3ab7/QFTModel/ONModel3D/StatisticalMechanics/Susceptibility/Challenge.lean#L46-L57) use `54bf7118`, fingerprint `dd66403955b7b794`. The [chessboard comparison](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/eec247ec968c58258e47cbf01b7e26f3f39beb92/research/phase-diagram/work/neutrality/tile.md#L3-L10) gives the squared logarithm in the pressure bound and [convex conjugacy](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/eec247ec968c58258e47cbf01b7e26f3f39beb92/research/phase-diagram/work/neutrality/tile.md#L61-L70) gives one logarithm in the energy bound. The constant and small-argument radius are uniform on compact temperature ranges in the divergence set. This supersedes the earlier correction by an exponential in the square root of a logarithm.

## Ordered cylinder

* [Statement](https://github.com/ACACIA0047/constructive-qft-comparator/blob/a3f09eb772adb682d96ac4463ac87a7f48166b0d/QFTModel/ONModel3D/StatisticalMechanics/Cylinder/Challenge.lean) and [normalization](https://github.com/ACACIA0047/constructive-qft-comparator/blob/a3f09eb772adb682d96ac4463ac87a7f48166b0d/QFTModel/ONModel3D/StatisticalMechanics/Cylinder/Definition.lean). [Bulk stiffness](../../../ONModel3D/StatisticalMechanics/Stiffness/Result.lean#L22-L29) supplies the measured coefficient. Compare the [periodic square](../../../ONModel3D/StatisticalMechanics/FixedCenter/Large/Charge/Torus.lean#L21-L27) and [fixed-width transfer](../../../ONModel3D/StatisticalMechanics/FixedCenter/Large/Charge/Rate.lean#L20-L33). The latter alone does not identify the spectrum in each internal representation.
* Start with [opposite-layer affinity](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/cf2f7114d185c56dff1cb197ce528f07e8be1410/research/phase-diagram/work/doubling/affinity.md#L19-L52) and [the transverse oscillator spectrum](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/cf2f7114d185c56dff1cb197ce528f07e8be1410/research/phase-diagram/work/doubling/oscillator.md#L3-L60). Count copies before tensoring by the representation space. [Uniform spectral counts](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/cf2f7114d185c56dff1cb197ce528f07e8be1410/research/phase-diagram/work/doubling/oscillator.md#L174-L183) use fixed intervals **after** the Casimir shift, with endpoints avoiding the oscillator frequencies. The case with no momentum label sums over all momenta. The empty occupation is included.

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

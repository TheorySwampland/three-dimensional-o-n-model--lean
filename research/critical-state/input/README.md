# Critical state

The [model definitions](../../../ONModel3D/Definition.lean) and the [one-component identification](../../../ONModel3D/Definition/Ising.lean) come from statement revision `df122a5ea6f3588a7401d7cdcfb9c9239ad2175a`. The local module prefix is `ONModel3D` so that the Ising dependency can supply `QFTModel`. All declaration names are unchanged. The following are the targets in `QFTModel.ONModel3D.StatisticalMechanics`.

```lean
theorem exists_unique_critical_free_state (N : ℕ+) :
    ∃! ν : ProbabilityMeasure (SpinConfiguration N), IsFreeBoundaryState (criticalBeta N) ν

theorem exists_unique_critical_gibbs_state (N : ℕ+) :
    ∃ ν : CriticalState N, IsTranslationInvariant ν.val ∧
      ∀ μ : ProbabilityMeasure (SpinConfiguration N), IsGibbsState (criticalBeta N) μ ↔ μ = ν.val
```

The free state is defined by convergence on every continuous cylinder test. The Gibbs condition asks for invariance under resampling any finite region with its exterior held fixed. Both statements use the onset of bulk magnetization at zero external field.

## Five orthogonal planes

The [candidate argument](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/a1e1c086212e65f56a64230df8893e825b07c0ee/research/phase-diagram/work/centerstep/center.md#L3-L13) adds the cases $N=10,11$ to the [existing range](../../../ONModel3D/StatisticalMechanics/FixedCenter/Moderate/Result.lean#L24-L45). The targets below belong to the namespace `QFTModel.ONModel3D.StatisticalMechanics.FixedCenter`, with `MeasureTheory` and `PhaseDiagram` open.

```lean
theorem free_of_zero_of_five_planes {N : ℕ+} {β : ℝ} (hN : 10 ≤ N.val) (hβ : 0 < β)
    (hz : spontaneousMagnetization N β = 0) :
    IsFreeBoundaryState β (isotropicState N β)

theorem exists_unique_critical_free_state_of_five_planes (N : ℕ+) (hN : 10 ≤ N.val) :
    ∃! ν : ProbabilityMeasure (SpinConfiguration N), IsFreeBoundaryState (criticalBeta N) ν
```

Both conclusions concern the ordinary free cube at the fixed origin. The first takes zero spontaneous magnetization as its temperature condition. The second uses its established vanishing at `criticalBeta N`. Neither conclusion requires equality with the susceptibility threshold. [Both proof terms](../../../ONModel3D/StatisticalMechanics/FixedCenter/Five/Result.lean#L16-L24) were checked at `7de486df`. They cover every $N\ge10$. The next candidate argument treats $N=8,9$.

## Four orthogonal planes

The [four-plane estimate](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/22718a69922430bf665ac1f8c201b8911949693b/research/phase-diagram/work/centerstep/move.md#L3-L14) adds $N=8,9$ at every zero of spontaneous magnetization. Use [G47–G59](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/22718a69922430bf665ac1f8c201b8911949693b/research/phase-diagram/RESULT.md#L424-L436), including [the log-power exponent](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/22718a69922430bf665ac1f8c201b8911949693b/research/phase-diagram/work/centerstep/move.md#L5-L14). The primary outputs are the two statements below in `QFTModel.ONModel3D.StatisticalMechanics.FixedCenter` with `MeasureTheory` and `PhaseDiagram` open. Retain the original cube, fixed origin and full sequence of integer radii.

```lean
theorem free_of_zero_of_four_planes {N : ℕ+} {β : ℝ} (hN : 8 ≤ N.val) (hβ : 0 < β)
    (hz : spontaneousMagnetization N β = 0) :
    IsFreeBoundaryState β (isotropicState N β)

theorem exists_unique_critical_free_state_of_four_planes (N : ℕ+) (hN : 8 ≤ N.val) :
    ∃! ν : ProbabilityMeasure (SpinConfiguration N), IsFreeBoundaryState (criticalBeta N) ν
```

The candidate argument also covers centered rectangular boxes of bounded aspect ratio. The two targets concern cubes. The range $5\le N\le7$ and the comparison of arbitrary Gibbs states remain separate questions.

## Reference

* The [Ising proof](https://github.com/TheoryLandscape/three-dimensional-ising-model-lean/blob/556d5061f6ba8ddf87e684cc077620ae24f5ca06/IsingI/Gibbs/Main.lean#L16-L51) uses Boolean spins and the threshold from plus boundary conditions. Its reuse requires identifying the laws and thresholds.
* The [bulk threshold](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/5b5c1ac47d93a8a1a18bf74b27b8a52b5a928f60/research/ising-to-o-n/work/continuity/boundary.md) and [classification](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/5b5c1ac47d93a8a1a18bf74b27b8a52b5a928f60/research/ising-to-o-n/work/continuity/sphere.md) arguments treat translation-invariant states for $N\ge2$.
* The [zero-field comparison](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/5b5c1ac47d93a8a1a18bf74b27b8a52b5a928f60/research/ising-to-o-n/work/ising-ii/positive.md#回到零场) treats fixed observation points for $N=2,3,4$.
* The [parallel-layer argument](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/5b5c1ac47d93a8a1a18bf74b27b8a52b5a928f60/research/ising-to-o-n/work/os/vector/bridge.md#结论) compares states invariant under two coordinate translations. The second target allows all Gibbs states.

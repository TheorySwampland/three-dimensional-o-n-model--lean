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

## Reference

* The [Ising proof](https://github.com/TheoryLandscape/three-dimensional-ising-model-lean/blob/556d5061f6ba8ddf87e684cc077620ae24f5ca06/IsingI/Gibbs/Main.lean#L16-L51) uses Boolean spins and the threshold from plus boundary conditions. Its reuse requires identifying the laws and thresholds.
* The [bulk threshold](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/5b5c1ac47d93a8a1a18bf74b27b8a52b5a928f60/research/ising-to-o-n/work/continuity/boundary.md) and [classification](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/5b5c1ac47d93a8a1a18bf74b27b8a52b5a928f60/research/ising-to-o-n/work/continuity/sphere.md) arguments treat translation-invariant states for $N\ge2$.
* The [zero-field comparison](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/5b5c1ac47d93a8a1a18bf74b27b8a52b5a928f60/research/ising-to-o-n/work/ising-ii/positive.md#回到零场) treats fixed observation points for $N=2,3,4$.
* The [parallel-layer argument](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/5b5c1ac47d93a8a1a18bf74b27b8a52b5a928f60/research/ising-to-o-n/work/os/vector/bridge.md#结论) compares states invariant under two coordinate translations. The second target allows all Gibbs states.

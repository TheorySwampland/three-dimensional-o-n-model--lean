# Critical spin field

The statement revision is `7122287ec6d9364aca008c66acc907063b113e44`. The declaration fingerprint is `7e5da68404760fee`. The [model definitions](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Definition.lean) keep the original names. Source modules in this project start with `ONModel3D`. The new joint axioms are imported from [OsterwalderSchrader](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Definition/OsterwalderSchrader.lean) and [Wightman](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Definition/Wightman.lean) to keep the pinned Ising package's `QFTInfra` root intact.

## Statement

```lean
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory QFTInfra.WightmanAxiom

theorem exists_nonzero_qft_limit (N : ℕ+) :
    ∃ (ν : ProbabilityMeasure (SpinConfiguration N)) (z : Spacing → Spacing)
      (F : Spacing → SpinConfiguration N → Field N),
      IsCriticalSpinState ν ∧ IsLatticeField z F ∧
      (∀ a : ℕ → Spacing, Vanishing a →
        ∃ (k : ℕ → ℕ) (μ : FieldLaw N) (S : MomentFamily N) (W : JointDistribution 2 (Fin N)),
          StrictMono k ∧ IsSpinLimit ν F (a ∘ k) μ S W) ∧
      ∃ (a : ℕ → Spacing) (μ : FieldLaw N) (S : MomentFamily N) (W : JointDistribution 2 (Fin N)),
        IsSpinLimit ν F a μ S W ∧ HasNonzeroTwoPoint W
```

## Argument

* [Bulk ordering threshold](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/96786be8f9a9e6c68a0c4aa398719c2453ce3707/research/ising-to-o-n/work/continuity/boundary.md) and [classification at a fixed temperature](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/96786be8f9a9e6c68a0c4aa398719c2453ce3707/research/ising-to-o-n/work/continuity/sphere.md) identify the choice of state. Use `criticalBeta N` from the [lattice definition](../../../ONModel3D/Definition.lean).
* [Spin-field construction](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/96786be8f9a9e6c68a0c4aa398719c2453ce3707/research/ising-to-o-n/work/continuity/endpoint.md) gives the moment estimates for finite spin dimension. Its argument for the periodic susceptibility threshold also applies at the bulk threshold by the first reference.
* [Joint moments and reconstruction](https://github.com/TheorySwampland/three-dimensional-o-n-model/blob/96786be8f9a9e6c68a0c4aa398719c2453ce3707/research/ising-to-o-n/work/os/field.md) treats the two-component case and explains the common positive form, ordered times, mixed labels and nonzero reflected pairing.
* The [full Ising limit](https://github.com/TheoryLandscape/three-dimensional-ising-model-lean/blob/556d5061f6ba8ddf87e684cc077620ae24f5ca06/UniqueCFT/Model/UniqueLimit.lean#L29) fixes a single normalization and reconstruction before choosing the mesh. Use `IsFieldLimit.along_mesh` for each prescribed sequence. This is stronger than selecting one mesh in Ising I.
* For a normalization fixed by the vector construction, [Ising I, A₂](https://github.com/TheoryLandscape/three-dimensional-ising-model-lean/blob/556d5061f6ba8ddf87e684cc077620ae24f5ca06/IsingI/Universal.lean#L52) supplies scalar reconstruction for each nonzero weak limit in the same units. Transfer the law by the sole coordinate of the test. Both routes require the scalar and one-label formulations to agree. The signed-test variance clause and the shared vacuum need explicit proofs. Scalar reconstruction alone does not settle mixed words for multiple components.

## Source map

The original definition files `Lattice.lean`, `Moment.lean` and `Wick.lean` are under [Definition](../../../ONModel3D/QuantumFieldTheory/SpinField/Critical/Definition/). The two multiplet modules retain their `QFTInfra` declaration namespaces. Only module paths change. All joint tests and labels must use the same limit and vacuum.

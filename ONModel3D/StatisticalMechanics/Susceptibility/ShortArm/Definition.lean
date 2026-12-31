module

public import ONModel3D.StatisticalMechanics.Susceptibility.Definition

/-! Fixed windows with arbitrary prescribed exterior spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm

open Filter MeasureTheory

variable {N : ℕ+}

/-- Each continuous test in a fixed finite window converges uniformly
over deterministic choices of the exterior spins, which may vary with R. -/
def UniformLimit (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ (S : Finset Site) (F : C(Pattern N S, ℝ)) (ε : ℝ), 0 < ε →
    ∀ᶠ R : ℕ in atTop, ∀ τ : SpinConfiguration N,
      |finiteExpectation β (box R) (fun x => (τ x).val)
        (fun η => F (fun i => fillRegion (box R) τ η i.val)) -
          ∫ σ, F (fun i => σ i.val) ∂ν.toMeasure| < ε

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm
end

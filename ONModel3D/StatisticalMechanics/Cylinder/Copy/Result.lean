module

public import ONModel3D.StatisticalMechanics.Cylinder.Copy.Support
import Mathlib.Tactic

/-! Bounded energy windows have finite multiplicity, given a single
convergent heat sum and finite multiplicity at each point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Copy

open Module

theorem sum_of_finite_support {ι M : Type*} [AddCommMonoid M] [Module ℂ M]
    {P : ι → Submodule ℂ M} (hi : iSupIndep P) (hf : ∀ i, Module.Finite ℂ (P i))
    (hs : {i | P i ≠ ⊥}.Finite) :
    Module.Finite ℂ (↥(⨆ i, P i)) ∧
    HasSum (fun i => finrank ℂ (P i)) (finrank ℂ (↥(⨆ i, P i))) := by
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup ℂ
  exact finite_sum hi hf hs

variable {N d L : ℕ+} {β ρ lead c ε : ℝ} {R : Action N d} {p : Option Momentum} {r : ℕ}

theorem window (hT : TraceEstimate β ρ lead c L R p r ε) {I : Set ℝ} (hI : BddAbove I) :
    Module.Finite ℂ (copies β lead L R p I) ∧
      HasSum (fun E : I => finrank ℂ (copies β lead L R p {E.val}))
        (finrank ℂ (copies β lead L R p I)) := by
  have hf : {E : I | copies β lead L R p {E.val} ≠ ⊥}.Finite := by
    have he := (finite_support hT hI).preimage
      (f := fun e : I => e.val) Subtype.coe_injective.injOn
    exact he.subset fun e h => ⟨e.property,h⟩
  rw [decomposition β lead L R p I]
  exact sum_of_finite_support (P := fun E : I => copies β lead L R p {E.val})
    ((independent_of_trace hT).comp Subtype.coe_injective) (fun e => hT.1 e.val) hf

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Copy
end

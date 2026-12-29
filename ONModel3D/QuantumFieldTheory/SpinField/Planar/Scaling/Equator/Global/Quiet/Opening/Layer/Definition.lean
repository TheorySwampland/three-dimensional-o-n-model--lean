module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Frame

/-! A local layer bound for a family of planar records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Opening

open Filter MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy.Sweep (cell)
open Stress.Fixed.Construction.Displacement.Report (Layer.cmi)
open Arm.Opening.Guard (Flat Column spot)

/-- A narrow column is almost independent of sites a fixed distance away
after reading the nearby part of a planar record. -/
def Local (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℝ → ℝ → Set (Set ℂ)) : Prop :=
  ∀ s ε : ℝ, 0 < s → 0 < ε → ∃ w : ℝ, 0 < w ∧ ∀ᶠ r : ℝ in atTop,
    ∀ ω : Circle × ℂ, ω.2 ∈ cell → ∀ e : ℝ, 0 < e → e ≤ w →
      ∀ Z ∈ R r e, ∀ J P Q : Finset Site, Flat J → Flat P →
        (∀ x ∈ J, spot ω x ∈ Z) → (∀ x ∈ P, spot ω x ∈ Column w r) →
        (∀ x : Site, x 0 = 0 → ∀ y ∈ P, ‖x - y‖ ≤ s*r → spot ω x ∈ Z → x ∈ J) →
        (∀ x ∈ P, ∀ y ∈ Q, s*r ≤ ‖x - y‖) → Layer.cmi ν J P Q ≤ ε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Opening
end

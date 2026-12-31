module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Separate.Weight
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Symmetry of imaginary angular evolution gives the interior three-term inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Separate

open Critical Filter MeasureTheory Real
open Recovery.Plane (space project vacuum)
open UniqueCFT.Modular
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H} {M : VonNeumannAlgebra H}
    {c a : ℝ} {X : Field 2 → ℝ}

variable {Ω : H} {Y Z : Field 2 → ℝ} {L δ : ℝ}
    {U : ℝ → H →ₗᵢ[ℂ] H} {ξ η ζ : H}

theorem recurrence (hc : Cyclic M.commutant Ω) (hj : j (vacuum Q) = Ω)
    (h : TraceAction M j c X) (k : TraceAction M j c Y) (l : TraceAction M j c Z)
    (h₁ : TraceAction M j (δ*L) (fun w => Y w - X w))
    (h₂ : TraceAction M j (δ*L) (fun w => Z w - Y w))
    (hd : 0 < δ)
    (ha : Reach (fun t => U t) ((h.exponential hd.le).op ξ) η δ)
    (hb : Reach (fun t => U t) ((k.exponential hd.le).op η) ζ δ) :
    ‖weight k hd.le η‖ ^ 2 ≤ exp (2*(δ^2*L/2)) * ‖weight h hd.le ξ‖ * ‖weight l hd.le ζ‖ := by
  have he := Reach.symmetric (U := U) hd ha hb
  have hs : ‖weight k hd.le η‖ ^ 2 = ‖⟪η,(k.exponential hd.le).op η⟫_ℂ‖ := by
    rw [norm_inner_symm,symmetric hc hj k hd.le η η,inner_self_eq_norm_sq_to_K,
      norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)]
  rw [hs,he,symmetric hc hj h hd.le ξ ζ]
  refine (norm_inner_le_norm _ _).trans ?_
  have h₃ := (shift_bound hc hj h k h₁ hd.le ζ).trans
    (mul_le_mul_of_nonneg_left (shift_bound hc hj k l h₂ hd.le ζ) (exp_pos _).le)
  refine (mul_le_mul_of_nonneg_left h₃ (norm_nonneg (weight h hd.le ξ))).trans_eq ?_
  rw [← mul_assoc (exp _) (exp _),← exp_add,
    show δ/2*(δ*L)+δ/2*(δ*L) = 2*(δ^2*L/2) by ring]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Separate
end

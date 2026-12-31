module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Separate.Product
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Compare neighboring positive square roots by exponentiating the bounded logarithmic difference. -/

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

variable {Ω : H} {Y : Field 2 → ℝ} {b d δ : ℝ}

theorem backward (h : TraceAction M j c X) : TraceAction M j c (fun w => -X w) := by
  simpa only [abs_neg,abs_one,one_mul,neg_one_mul] using h.smul (-1)

def weight (h : TraceAction M j c X) (hd : 0 ≤ δ) :=
  (h.exponential (div_nonneg hd zero_le_two)).op

theorem weight_bound (h : TraceAction M j c X) (hd : 0 ≤ δ) (ξ : H) :
    ‖weight h hd ξ‖ ≤ exp (δ/2*c) * ‖ξ‖ :=
  ContinuousLinearMap.le_of_opNorm_le _ (h.exponential (div_nonneg hd zero_le_two)).op_norm ξ

variable (hc : Cyclic M.commutant Ω) (hj : j (vacuum Q) = Ω)

include hc hj

theorem undo (h : TraceAction M j c X) (hd : 0 ≤ δ) (ξ : H) :
    ‖ξ‖ ≤ exp (δ/2*c) * ‖weight h hd ξ‖ := by
  have he : weight (backward h) hd (weight h hd ξ) = ξ := by
    unfold weight
    refine invert hc hj _ _ (fun w => ?_) ξ
    rw [← exp_add,show δ/2 * -X w + δ/2 * X w = 0 by ring,exp_zero]
  have hp := weight_bound (backward h) hd (weight h hd ξ)
  rwa [he] at hp

theorem twice (h : TraceAction M j c X) (hd : 0 ≤ δ) (ξ : H) :
    weight h hd (weight h hd ξ) = (h.exponential hd).op ξ := by
  unfold weight
  refine compose hc hj _ _ _ (fun w => ?_) ξ
  rw [← exp_add,show δ/2 * X w + δ/2 * X w = δ*X w by ring]

theorem shift_bound (h : TraceAction M j c X) (k : TraceAction M j b Y)
    (hΔ : TraceAction M j d (fun w => Y w - X w)) (hd : 0 ≤ δ) (ξ : H) :
    ‖weight h hd ξ‖ ≤ exp (δ/2*d) * ‖weight k hd ξ‖ := by
  have he : weight (backward hΔ) hd (weight k hd ξ) = weight h hd ξ := by
    unfold weight
    refine compose hc hj _ _ _ (fun w => ?_) ξ
    rw [← exp_add,show δ/2 * -(Y w - X w) + δ/2 * Y w = δ/2 * X w by ring]
  exact he ▸ weight_bound (backward hΔ) hd (weight k hd ξ)

theorem symmetric (h : TraceAction M j c X) (hd : 0 ≤ δ) (ξ η : H) :
    ⟪(h.exponential hd).op ξ,η⟫_ℂ = ⟪weight h hd ξ,weight h hd η⟫_ℂ := by
  rw [← twice hc hj h hd ξ]
  have hs : ContinuousLinearMap.adjoint (weight h hd) = weight h hd :=
    (h.exponential (div_nonneg hd zero_le_two)).op_self
  exact (congrArg (fun B : H →L[ℂ] H => ⟪B (weight h hd ξ),η⟫_ℂ) hs.symm).trans
    (ContinuousLinearMap.adjoint_inner_left _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Separate
end

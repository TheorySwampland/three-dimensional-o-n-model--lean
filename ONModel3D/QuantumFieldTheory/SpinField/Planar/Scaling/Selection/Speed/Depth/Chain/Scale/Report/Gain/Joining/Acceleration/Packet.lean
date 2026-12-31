module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Propagation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pass from the exact high residual to the low representative
seen at the parent scale. The inverse cost is cancelled before
the child is translated or inserted into the average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology

open Network.Flow Network.Flow.Slot Calibration.High

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {u γ : ℝ} {η : Wide} {h : Room F u η γ} {p : Placement F u}
    {H U : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [NormedSpace ℝ U] (m : Panel h p H U)

local notation "E" => Mass F u

def packet : U →L[ℝ] E := m.S - (m.remnant 0).comp m.S

def restored (n : ℕ) (L : U ≃L[ℝ] U) : U →L[ℝ] E :=
  packet m + (m.remnant n).comp (m.S.comp L.symm.toContinuousLinearMap)

def error (C : ℝ) (n : ℕ) : ℝ := m.gain * ‖m.S‖ * C * m.α^n

omit [CompleteSpace H] in
theorem error_limit (C : ℝ) : Tendsto (error m C) atTop (𝓝 0) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one m.split.back.1 m.split.back.2
  simpa only [mul_zero] using! ht.const_mul (m.gain * ‖m.S‖ * C)

variable {C : ℝ} {L : U ≃L[ℝ] U} {n : ℕ}

theorem restored_exact (hm : ∀ x, m.i (L x) = (m.t^n) (m.i x)) (x : U) :
    m.lift n (m.S x) = restored m n L (L x) := by
  rw [m.decompose (m.S x) (m.S (L x)) n (by rw [m.project_S,m.project_S,hm])]
  change _ = m.S (L x) - m.remnant 0 (m.S (L x)) + m.remnant n (m.S (L.symm (L x)))
  rw [L.symm_apply_apply,add_comm]

omit [CompleteSpace H] in
theorem restored_offset (hL : ∀ x, ‖L.symm x‖ ≤ C*(m.α * (m.a*γ))^n * ‖x‖) (x : U) :
    ‖restored m n L x - packet m x‖ ≤ error m C n * ‖x‖ := by
  have hr := mul_pos m.positive h.radius
  have hg : 0 ≤ m.gain := norm_nonneg _
  have ha : (m.a*γ)⁻¹^n * (m.α * (m.a*γ))^n = m.α^n := by
    rw [← mul_pow,mul_comm m.α,inv_mul_cancel_left₀ hr.ne']
  change ‖packet m x + m.remnant n (m.S (L.symm x)) - packet m x‖ ≤ _
  rw [add_sub_cancel_left]
  have hs := (m.S.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hL x) (norm_nonneg _))
  have hu : ‖m.remnant n‖ ≤ m.gain * ((m.a*γ)⁻¹)^n :=
    residual_le h p m.v m.r m.positive n
  refine ((m.remnant n).le_opNorm _).trans ((mul_le_mul hu hs (norm_nonneg _) (by positivity)).trans_eq ?_)
  rw [error,← ha]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end

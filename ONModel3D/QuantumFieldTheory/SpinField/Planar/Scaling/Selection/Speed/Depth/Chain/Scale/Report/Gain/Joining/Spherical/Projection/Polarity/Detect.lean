module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Shift.Covariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A signal decaying at the renewal rate has no low component. Only finite reads at the origin are needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity

open Network Network.Flow Network.Flow.Slot Calibration.High
open Filter Acceleration
open scoped Topology

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {u γ : ℝ} {η : Wide} {h : Room F u η γ} {p : Placement F u}
    {H L : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup L] [NormedSpace ℝ L] (m : Panel h p H L)

local notation "E" => Mass F u
local notation "τ" => (m.a*γ)

omit [CompleteSpace H] in
theorem detect (hf : Shift.FiniteRead m) (y : L) (C : ℝ)
    (hy : ∀ n : ℕ, ‖m.lift n (m.S y)‖ ≤ (τ⁻¹)^n*C) : y = 0 := by
  have ht := mul_pos m.positive h.radius
  have hα := m.split.back.1
  let f := m.i.comp (m.Q.comp (Shift.move 0))
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one hα m.split.back.2
  have he : ‖m.i y‖ ≤ 0 := by
    have hl : Tendsto (fun n : ℕ => m.α^n * (‖f‖ * C)) atTop (𝓝 0) := by
      simpa only [zero_mul] using hz.mul_const (‖f‖ * C)
    refine ge_of_tendsto hl ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have h₀ := motion_lower m n y
    rw [← hf.origin n hn] at h₀
    have hb := f.le_opNorm_of_le (hy n)
    refine h₀.trans ((mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_)
    rw [mul_pow,inv_pow]
    have ht' : τ^n ≠ 0 := (pow_pos ht n).ne'
    field_simp
  exact m.injective ((norm_le_zero_iff.mp he).trans (map_zero _).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity
end

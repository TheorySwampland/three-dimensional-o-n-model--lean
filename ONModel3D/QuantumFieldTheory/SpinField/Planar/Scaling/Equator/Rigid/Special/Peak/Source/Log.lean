module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The compensated logarithm has a convergent radial integral in the
vacuum kernel. Its primitive vanishes at the lower endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source

open Filter MeasureTheory Set Real
open scoped Topology

def logRemainder (q : ℝ) : ℝ := q - log (1 + q)

theorem logRemainder_nonneg {q : ℝ} (hq : 0 ≤ q) : 0 ≤ logRemainder q := by
  unfold logRemainder
  linarith only [log_le_sub_one_of_pos (show 0 < 1 + q by positivity)]

theorem logRemainder_linear {q : ℝ} (hq : 0 ≤ q) : logRemainder q ≤ q :=
  sub_le_self _ (log_nonneg (le_add_of_nonneg_right hq))

theorem logRemainder_quadratic {q : ℝ} (hq : 0 ≤ q) : logRemainder q ≤ q ^ 2 := by
  have hp : 0 < 1 + q := by positivity
  have h : logRemainder q ≤ q ^ 2 / (1 + q) := by
    calc
      _ ≤ q - (1 - (1 + q)⁻¹) := sub_le_sub_left (one_sub_inv_le_log_of_pos hp) _
      _ = _ := by field_simp; ring
  exact h.trans (div_le_self (sq_nonneg _) (le_add_of_nonneg_right hq))

private def boundary (r : ℝ) : ℝ := logRemainder (r ^ 2 / 4) / (3 * r ^ 3)

private def primitive (r : ℝ) : ℝ := arctan (r / 2) / 12 - boundary r

private theorem lower : ContinuousWithinAt primitive (Ici 0) 0 := by
  have hb : Tendsto boundary (𝓝[≥] 0) (𝓝 0) := by
    have hl : Tendsto (fun r : ℝ => r / 48) (𝓝[≥] 0) (𝓝 0) := by
      simpa using (show ContinuousWithinAt (fun r : ℝ => r / 48) (Ici 0) 0 by fun_prop).tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact div_nonneg (logRemainder_nonneg (by positivity))
        (mul_nonneg (by norm_num) (pow_nonneg hr 3))
    · filter_upwards [self_mem_nhdsWithin] with r hr
      rcases (show 0 ≤ r from hr).eq_or_lt with he | hp
      · simp [boundary, ← he]
      exact (div_le_div_of_nonneg_right (logRemainder_quadratic (q := r ^ 2 / 4)
        (by positivity)) (by positivity : 0 ≤ 3 * r ^ 3)).trans_eq (by field_simp; ring)
  have h : ContinuousWithinAt (fun r : ℝ => arctan (r / 2) / 12) (Ici 0) 0 := by fun_prop
  simpa [ContinuousWithinAt, primitive, boundary] using! h.tendsto.sub hb

private theorem upper : Tendsto primitive atTop (𝓝 (π / 24)) := by
  have hb : Tendsto boundary atTop (𝓝 0) := by
    have hl : Tendsto (fun r : ℝ => r⁻¹ / 12) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).div_const 12
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      exact div_nonneg (logRemainder_nonneg (by positivity)) (by positivity)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      exact (div_le_div_of_nonneg_right (logRemainder_linear (q := r ^ 2 / 4)
        (by positivity)) (by positivity : 0 ≤ 3 * r ^ 3)).trans_eq (by field_simp; norm_num)
  have ht : Tendsto (fun r : ℝ => r / 2) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  have h := ((tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp ht).div_const 12
  rw [show π / 24 = π / 2 / 12 - 0 by ring]
  exact h.sub hb

private theorem derivative {r : ℝ} (hr : 0 < r) :
    HasDerivAt primitive (logRemainder (r ^ 2 / 4) / r ^ 4) r := by
  have h₁ := (hasDerivAt_arctan (r / 2)).comp r ((hasDerivAt_id' r).div_const 2)
  have hq := ((hasDerivAt_id' r).pow 2).div_const 4
  have h₂ := hq.sub ((hq.const_add 1).log (show 1 + r ^ 2 / 4 ≠ 0 by positivity))
  have h₃ := ((hasDerivAt_id' r).pow 3).const_mul 3
  convert (h₁.div_const 12).sub (h₂.div h₃ (show 3 * r ^ 3 ≠ 0 by positivity)) using 1
  · rfl
  · unfold logRemainder
    norm_num only [Nat.reduceSub, Nat.cast_ofNat, pow_one, one_mul, mul_one, Pi.sub_apply, Pi.pow_apply]
    rw [show 1 + (r / 2) ^ 2 = 1 + r ^ 2 / 4 by ring]
    field_simp [show 4 + r ^ 2 ≠ 0 by positivity]
    ring

theorem radial_log_integral :
    (∫ r in Ioi (0 : ℝ), logRemainder (r ^ 2 / 4) / r ^ 4) = π / 24 := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg lower (fun _ hr => derivative hr)
    (fun _ _ => div_nonneg (logRemainder_nonneg (by positivity)) (by positivity)) upper
  simpa [primitive, boundary] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source
end

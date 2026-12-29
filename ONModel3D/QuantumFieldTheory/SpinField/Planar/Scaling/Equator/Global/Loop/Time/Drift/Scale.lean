module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Secant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common exponential decay rate throughout each band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Drift

open Filter Real Set
open scoped Topology

/-- Relative arm length in the kth band of apertures. -/
def span (k : ℕ) := exp (-(k : ℝ) / 10)

def exponent (γ : ℝ) := min (7/50) (γ/10)

variable {γ z x : ℝ} {k : ℕ}

theorem span_mem (k : ℕ) : span k ∈ Ioc (0:ℝ) 1 :=
  ⟨exp_pos _, exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (Nat.cast_nonneg k)) (by norm_num))⟩

theorem exponent_pos (hγ : 0 < γ) : 0 < exponent γ :=
  lt_min (by norm_num) (by positivity)

theorem span_tendsto : Tendsto span atTop (𝓝[>] (0:ℝ)) := by
  have h := tendsto_exp_neg_atTop_nhds_zero.comp
    (Tendsto.atTop_div_const (by norm_num : (0:ℝ)<10) (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun _ => exp_pos _⟩
  unfold span
  simpa only [neg_div,Function.comp_def] using h

theorem cut_power (hz : z ≤ 0) (hx : x ≤ Window.aperture z k) :
    (exp x)^(3/200:ℝ)/span k ≤ exp (-exponent γ * k) := by
  rw [span, rpow_def_of_pos (exp_pos x), log_exp, ← exp_sub, exp_le_exp]
  have he : exponent γ ≤ 7/50 := min_le_left _ _
  unfold Window.aperture at hx
  linarith only [hx,hz,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg k : (0:ℝ)≤k)]

theorem sweep_power (hz : z ≤ 0) (hx : x ≤ Window.aperture z k) :
    (exp x)^(1/8:ℝ) ≤ exp (-exponent γ * k) := by
  rw [rpow_def_of_pos (exp_pos x), log_exp, exp_le_exp]
  have he : exponent γ ≤ 7/50 := min_le_left _ _
  unfold Window.aperture at hx
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  linarith only [hx,hz,hk,mul_le_mul_of_nonneg_right he hk]

theorem arm_power (γ : ℝ) (k : ℕ) :
    span k ^ γ ≤ exp (-exponent γ * k) := by
  rw [span, rpow_def_of_pos (exp_pos _), log_exp, exp_le_exp]
  have he : exponent γ ≤ γ/10 := min_le_right _ _
  linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg k : (0:ℝ)≤k)]

theorem cut_small (hz : z ≤ 0) (D : ℝ) (hD : 0 ≤ D) (hγ : 0 < γ) :
    ∀ᶠ k in atTop, ∀ x ≤ Window.aperture z k,
      D * ((exp x)^(3/200:ℝ)/span k) ≤ 1 := by
  have ht := tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ) |>.const_mul_atTop (exponent_pos hγ))
  have h : Tendsto (fun n : ℕ => D * exp (-exponent γ * n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul, mul_zero] using ht.const_mul D
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with i hi x hx
  exact (mul_le_mul_of_nonneg_left (cut_power (γ := γ) hz hx) hD).trans (le_of_lt hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Drift
end

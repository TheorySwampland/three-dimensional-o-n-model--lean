module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Vacuum.Chord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The vacuum subtraction leaves an integrable collision remainder
throughout the polar interval. The two powers of the angular Jacobian
also absorb the logarithmic singularity at the antipode. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Vacuum

open Filter Real Set MeasureTheory
open scoped Topology

def polar (x : ℝ) : ℝ := 8 * π * sin (2 * x) ^ 2 * log (cos x ^ 2)

def excess (U : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  polar x * (f (2 * sin x) - U ^ 2 / (2 * sin x) ^ 6)

/-- Radial control after subtracting the vacuum two-point function. -/
structure Collision (f : ℝ → ℝ) (U K η : ℝ) : Prop where
  measurable : Measurable f
  bound : ∀ r ∈ Ioo (0 : ℝ) 2, |f r - U ^ 2 / r ^ 6| ≤ K * r ^ (η - 5)

variable {x U K η : ℝ} {f : ℝ → ℝ}

theorem chord_mem (hx : x ∈ Ioo 0 (π / 2)) : 2 * sin x ∈ Ioo (0 : ℝ) 2 := by
  have hc := cosine_pos hx
  have hs : sin x < 1 := by
    nlinarith only [sin_sq_add_cos_sq x, sq_pos_of_pos hc, sq_nonneg (sin x - 1)]
  exact ⟨mul_pos two_pos (sine_pos (Ioo_subset_Ioc_self hx)), by linarith only [hs]⟩

theorem polar_bound (hx : x ∈ Ioo 0 (π / 2)) :
    |polar x| ≤ 2 * π * (2 * sin x) ^ 4 := by
  have hc := cosine_pos hx
  have hp := pow_pos hc 2
  have hl := one_sub_inv_le_log_of_pos hp
  have hu := Real.log_nonpos hp.le (pow_le_one₀ hc.le (cos_le_one x))
  have hb : cos x ^ 2 * -log (cos x ^ 2) ≤ sin x ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hl hp.le
    rw [mul_sub, mul_one, mul_inv_cancel₀ hp.ne'] at h
    linarith only [h, sin_sq_add_cos_sq x]
  rw [polar, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 8 * π * sin (2 * x) ^ 2),
    abs_of_nonpos hu, sin_two_mul]
  linarith only [mul_le_mul_of_nonneg_left hb (mul_nonneg pi_pos.le (sq_nonneg (sin x)))]

theorem polar_vacuum (U : ℝ) (hx : x ∈ Ioo 0 (π / 2)) :
    polar x * (U ^ 2 / (2 * sin x) ^ 6) = π / 2 * U ^ 2 * kernel x := by
  have hs := sine_pos (Ioo_subset_Ioc_self hx)
  rw [polar, kernel, sin_two_mul]
  field_simp
  ring

theorem Collision.excess_le (h : Collision f U K η) (hK : 0 ≤ K) (hη : η ≤ 1)
    (hx : x ∈ Ioo 0 (π / 2)) :
    ‖excess U f x‖ ≤ 2 * π * K * x ^ (η - 1) := by
  have hr := chord_mem hx
  have hx' : x ≤ 2 * sin x := by
    have hl := Real.mul_le_sin hx.1.le hx.2.le
    have hm : (1 : ℝ) / 2 ≤ 2 / π := by
      rw [le_div_iff₀ pi_pos]
      linarith only [pi_le_four]
    linarith only [mul_le_mul_of_nonneg_right hm hx.1.le, hl]
  rw [excess, Real.norm_eq_abs, abs_mul]
  refine (mul_le_mul (polar_bound hx) (h.bound _ hr) (abs_nonneg _) (by positivity)).trans ?_
  calc
    _ = 2 * π * K * (2 * sin x) ^ (η - 1) := by
      rw [mul_mul_mul_comm, ← Real.rpow_natCast, ← Real.rpow_add hr.1,
        show (↑(4 : ℕ) : ℝ) + (η - 5) = η - 1 by norm_num; ring]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hx.1 hx' (sub_nonpos.mpr hη)) (by positivity)

theorem Collision.measurable_excess (h : Collision f U K η) : Measurable (excess U f) := by
  unfold excess polar
  have hf := h.measurable
  fun_prop

theorem integrable_power (K : ℝ) (hη : 0 < η) :
    IntegrableOn (fun x : ℝ => 2 * π * K * x ^ (η - 1)) (Ioo 0 (π / 2)) :=
  ((intervalIntegral.integrableOn_Ioo_rpow_iff pi_div_two_pos).mpr
    (by linarith only [hη] : -1 < η - 1)).const_mul _

theorem Collision.integrable_excess (h : Collision f U K η) (hK : 0 ≤ K) (hη : η ∈ Ioc 0 1) :
    IntegrableOn (excess U f) (Ioo 0 (π / 2)) := by
  refine (integrable_power K hη.1).mono' h.measurable_excess.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with _ hx using h.excess_le hK hη.2 hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Vacuum

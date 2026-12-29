module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reciprocal transfer ratios and the two entire probes -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency

open Filter Complex Metric Set
open scoped Topology

def fraction (z : ℂ) : ℂ := (1-z)/(1+z)

def window (odd : Bool) (m : ℕ) (z : ℂ) : ℂ :=
  probe odd (m * fraction z)

theorem fraction_inv {z : ℂ} (hz : z ≠ 0) : fraction z⁻¹ = -fraction z := by
  by_cases h : 1+z = 0
  · have : z = -1 := eq_neg_of_add_eq_zero_right h
    simp [this,fraction]
  have he : 1+z⁻¹ = (1+z)/z := by field_simp; ring
  rw [fraction,he,div_div_eq_mul_div,fraction,← neg_div]
  congr 1
  rw [sub_mul,inv_mul_cancel₀ hz,one_mul,neg_sub]

theorem window_reciprocal (odd : Bool) (m : ℕ) (z : ℂ) :
    window odd m (exp z) = phase odd * window odd m (exp (-z)) := by
  conv_lhs => rw [← neg_neg z,Complex.exp_neg]
  rw [window,fraction_inv (exp_ne_zero _),mul_neg,probe_neg]
  rfl

theorem half_denominator {z : ℂ} (hz : ‖z-1‖ ≤ 3/2) : 1/2 ≤ ‖1+z‖ := by
  have h := norm_sub_norm_le (2:ℂ) (1+z)
  rw [Complex.norm_two,show (2:ℂ)-(1+z) = 1-z by ring,norm_sub_rev] at h
  linarith only [hz,h]

theorem fraction_bound {z : ℂ} (hz : ‖z-1‖ ≤ 3/2) : ‖fraction z‖ ≤ 3 := by
  have h := half_denominator hz
  rw [fraction,norm_div,norm_sub_rev,div_le_iff₀ (lt_of_lt_of_le (by norm_num) h)]
  linarith only [h,hz]

theorem window_regular (odd : Bool) (m : ℕ) :
    DiffContOnCl ℂ (window odd m) (ball 1 (3/2)) := by
  apply DifferentiableOn.diffContOnCl
  intro z hz
  have hb := mem_closedBall_iff_norm.mp (closure_ball_subset_closedBall hz)
  have he : 1 + z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (half_denominator hb))
  exact ((probe_entire odd _).comp z
    ((((differentiableAt_const (1:ℂ)).sub differentiableAt_id).div
      ((differentiableAt_const (1:ℂ)).add differentiableAt_id) he).const_mul
        (m:ℂ))).differentiableWithinAt

theorem window_circle (odd : Bool) (m : ℕ) (z : ℂ) (hz : z ∈ sphere 1 (3/2)) :
    ‖window odd m z‖ ≤ (mass+1)*Real.exp (9*m) := by
  refine (probe_bound _ _).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ?_) (add_nonneg mass_pos.le zero_le_one))
  have h := Complex.abs_im_le_norm (m * fraction z)
  rw [norm_mul,Complex.norm_natCast] at h
  have hs := fraction_bound (mem_sphere_iff_norm.mp hz).le
  linarith only [h,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) m)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency
end

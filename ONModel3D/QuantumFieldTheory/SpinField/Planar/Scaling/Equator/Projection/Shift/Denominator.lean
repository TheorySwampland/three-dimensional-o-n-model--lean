module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift.Coefficient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The complex time denominator inside the thermal strip
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift

open Critical QFTInfra.Foundation Inversion ConformalFieldTheory.Ward
open UniqueCFT.Diamond (minkowski time)
open scoped Real Topology


open Complex UniqueCFT.Modular

variable {x y : Point 2} {η : ℝ} {z : ℂ}

def denominatorAt (z : ℂ) (x y : Point 2) : ℂ :=
  profile x y - rise x y * Complex.exp z - fall x y * Complex.exp (-z)

theorem denominator_continuous :
    Continuous (fun p : ℂ × Point 2 × Point 2 => denominatorAt p.1 p.2.1 p.2.2) := by
  unfold denominatorAt profile center rise fall minus plus minkowski
  fun_prop

theorem denominator_diff (x y : Point 2) :
    Differentiable ℂ (fun z => denominatorAt z x y) := by
  unfold denominatorAt
  fun_prop

theorem imaginary_re (η : ℝ) (x y : Point 2) :
    (denominatorAt (η * I) x y).re =
      profile x y - (rise x y + fall x y) * Real.cos η := by
  simp [denominatorAt, exp_re]
  ring

theorem imaginary_im (η : ℝ) (x y : Point 2) :
    (denominatorAt (η * I) x y).im = (fall x y - rise x y) * Real.sin η := by
  simp [denominatorAt, exp_im]
  ring

theorem at_zero (x y : Point 2) :
    denominatorAt 0 x y = ((-minkowski (x-y) (x-y) : ℝ) : ℂ) := by
  rw [interval_eq, denominatorAt]
  simp
  ring

theorem at_top (x y : Point 2) :
    denominatorAt (π * I) x y = (opening x y : ℂ) := by
  rw [opening_profile]
  apply Complex.ext
  · rw [imaginary_re]
    simp
    ring
  · rw [imaginary_im]
    simp

theorem recenter (z : ℂ) (x : Point 2) (hy : y ∈ region) :
    denominatorAt (z.im * I) x (flowPoint (-z.re) y) =
      (flowFactor (-z.re) y : ℂ) * denominatorAt z x y := by
  have h₁ : Complex.exp z = Real.exp z.re * Complex.exp (z.im * I) := by
    rw [ofReal_exp, ← exp_add, re_add_im]
  have h₂ : Complex.exp (-z) = Real.exp (-z.re) * Complex.exp (-(z.im * I)) := by
    rw [ofReal_exp, ofReal_neg, ← exp_add, ← neg_add, re_add_im]
  rw [denominatorAt, profile_move _ _ hy, rise_move _ _ hy, fall_move _ _ hy, neg_neg,
    denominatorAt, h₁, h₂]
  push_cast
  ring

theorem opening_pos (hx : x ∈ region) (hy : y ∈ region) : 0 < opening x y := by
  rw [opening_profile]
  exact add_pos (add_pos (profile_pos hx hy) (rise_pos hx hy)) (fall_pos hx hy)

theorem slit_vertical (hx : x ∈ region) (hy : y ∈ region) (h₀ : 0 < η) (hπ : η ≤ π) :
    denominatorAt (η * I) x y ∈ slitPlane := by
  rcases hπ.eq_or_lt with rfl | hπ
  · rw [at_top]
    exact ofReal_mem_slitPlane.mpr (opening_pos hx hy)
  have hs := Real.sin_pos_of_pos_of_lt_pi h₀ hπ
  by_cases he : fall x y = rise x y
  · left
    rw [imaginary_re, he]
    have hq := profile_sq hx hy
    rw [he] at hq
    have hp := rise_pos hx hy
    have ha := profile_pos hx hy
    have hb : rise x y + rise x y ≤ profile x y := by
      apply (sq_le_sq₀ (by positivity) ha.le).mp
      linarith only [hq]
    have ht : Real.cos η < 1 := by
      nlinarith only [Real.sin_sq_add_cos_sq η, sq_pos_of_pos hs]
    exact sub_pos.mpr ((mul_lt_of_lt_one_right (by positivity) ht).trans_le hb)
  · right
    rw [imaginary_im]
    exact mul_ne_zero (sub_ne_zero.mpr he) hs.ne'

theorem slit (hx : x ∈ region) (hy : y ∈ region) (hz : z ∈ Borchers.interior) :
    denominatorAt z x y ∈ slitPlane := by
  have h := slit_vertical hx (moves (-z.re) hy) hz.1 hz.2.le
  rw [recenter _ x hy] at h
  have hk := factor_pos (-z.re) hy
  rcases h with h | h
  · left
    rw [re_ofReal_mul] at h
    exact pos_of_mul_pos_right h hk.le
  · right
    rw [im_ofReal_mul] at h
    exact right_ne_zero_of_mul h

theorem vertical_lower (hx : x ∈ region) (hy : y ∈ region) (η : ℝ) :
    |minkowski (x-y) (x-y)| ≤ ‖denominatorAt (η * I) x y‖ := by
  have ha := profile_pos hx hy
  have hb := add_pos (rise_pos hx hy) (fall_pos hx hy)
  have hk : 4 * rise x y * fall x y ≤ profile x y * (rise x y + fall x y) := by
    rcases le_total (profile x y) (rise x y + fall x y) with h | h
    · exact (profile_sq hx hy).trans (by rw [sq]; exact mul_le_mul_of_nonneg_left h ha.le)
    · linarith only [sq_nonneg (rise x y - fall x y), mul_le_mul_of_nonneg_right h hb.le]
  have hp : 0 ≤ 2 * profile x y * (rise x y + fall x y) -
      4 * rise x y * fall x y * (1 + Real.cos η) := by
    have h := mul_le_mul_of_nonneg_left (Real.cos_le_one η)
      (show 0 ≤ 4 * rise x y * fall x y by
        have := rise_pos hx hy
        have := fall_pos hx hy
        positivity)
    linarith only [h, hk]
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
  rw [sq_abs, interval_eq, ← normSq_eq_norm_sq, normSq_apply, imaginary_re, imaginary_im]
  have hq := mul_nonneg (sub_nonneg.mpr (Real.cos_le_one η)) hp
  linarith only [hq, congrArg (fun r => (fall x y - rise x y) ^ 2 * r) (Real.sin_sq_add_cos_sq η)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift
end

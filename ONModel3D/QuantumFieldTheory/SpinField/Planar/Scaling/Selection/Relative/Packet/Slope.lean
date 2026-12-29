module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Moment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Past a threshold linear in the number of block steps, a
geometric spatial estimate absorbs the entire volume growth.
The threshold changes the layer cost by a polynomial in time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet

open Meet.Reading.Orbit Filter
open Meet.Reading.Orbit renaming weight → layerWeight
open scoped Topology

variable {D r ρ Z : ℝ} {p : ℕ}

theorem slope (hD : 0 ≤ D) (hr : 0 < r) (hu : r < 1) (hρ : 0 < ρ) (hp : 1 ≤ p) :
    ∃ (L : ℕ) (s : ℝ), 0 < s ∧ s < 1 ∧ ∀ t j : ℕ, L*t ≤ j →
      D^t * ((j+1:ℝ)*r^j) ≤ ((j+1:ℝ)*s^j)^p * ρ^t := by
  let s := r ^ (((p+1:ℕ):ℝ)⁻¹)
  have hs : 0 < s := Real.rpow_pos_of_pos hr _
  have he : s^(p+1) = r := Real.rpow_inv_natCast_pow hr.le (Nat.succ_ne_zero _)
  have hv : s < 1 := Real.rpow_lt_one hr.le hu (by positivity)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hs.le hv).const_mul D
  rw [mul_zero] at ht
  obtain ⟨L,hL⟩ := (ht.eventually (gt_mem_nhds hρ)).exists
  refine ⟨L,s,hs,hv,fun t j hj => ?_⟩
  have hb : D^t * s^j ≤ ρ^t := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (show D*s^L ≤ ρ from le_of_lt hL) t)
    rw [mul_pow,← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs.le hv.le hj) (by positivity)
  calc
    _ = ((j+1:ℝ)*(s^j)^p) * (D^t*s^j) := by
      rw [← he,pow_right_comm s (p+1) j,pow_succ]
      ring
    _ ≤ ((j+1:ℝ)^p*(s^j)^p) * ρ^t :=
      mul_le_mul (mul_le_mul_of_nonneg_right
        (le_self_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg j)) (by omega))
        (by positivity)) hb (by positivity) (by positivity)
    _ = _ := by rw [mul_pow]

theorem weight_add (k a b : ℕ) : layerWeight k (a+b) ≤ layerWeight k a * layerWeight k b := by
  rw [layerWeight,layerWeight,layerWeight,← mul_pow,Nat.cast_add]
  exact pow_le_pow_left₀ (by positivity)
    (by nlinarith only [show 0 ≤ (a:ℝ)*b by positivity]) k

theorem weight_mul (k a b : ℕ) : layerWeight k (a*b) ≤ layerWeight k a * layerWeight k b := by
  rw [layerWeight,layerWeight,layerWeight,← mul_pow,Nat.cast_mul]
  exact pow_le_pow_left₀ (by positivity)
    (by nlinarith only [Nat.cast_nonneg (α := ℝ) a,Nat.cast_nonneg (α := ℝ) b]) k

theorem shifted_radius (hZ : 0 ≤ Z) (H L m n t : ℕ) :
    layerWeight (m+1) (cutoff H n + L*t) + Z ≤
      (layerWeight (m+1) H * layerWeight (m+1) L + Z) * layerWeight (m+1) t * layerWeight (3*(m+1)) n := by
  rw [add_mul,add_mul]
  have hw (k n) := zero_le_one.trans (weight_one k n)
  refine add_le_add ?_ ((le_mul_of_one_le_right hZ (weight_one _ _)).trans
    (le_mul_of_one_le_right (mul_nonneg hZ (hw _ _)) (weight_one _ _)))
  refine (weight_add _ _ _).trans ((mul_le_mul (radius H n m) (weight_mul _ _ _)
    (hw _ _) (mul_nonneg (hw _ _) (hw _ _))).trans_eq ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet
end

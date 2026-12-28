module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact.Pair

/-! A compact cutoff in the relative lattice coordinate. Multiplying
the cutoff by a coordinate has uniformly bounded one-cell increments,
including at the two corners of the piecewise linear profile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact

open Critical Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement (step_mem negative_mem step_self)
open Stress.Fixed.Construction.Displacement renaming step → axis

def cut (m : ℕ) (d : Site) : ℝ := max (min (2 - ‖d‖ / m) 1) 0

def flux (m : ℕ) (i : Fin 3) (d : Site) : ℝ := cut m d * (d i : ℝ)

variable {m : ℕ} {d : Site}

theorem cut_nonneg (m : ℕ) (d : Site) : 0 ≤ cut m d := le_max_right _ _

theorem cut_le (m : ℕ) (d : Site) : cut m d ≤ 1 :=
  max_le (min_le_right _ _) zero_le_one

theorem cut_one (hm : 0 < m) (hd : d ∈ box m) : cut m d = 1 := by
  have h := (div_le_one (Nat.cast_pos (α := ℝ) |>.mpr hm)).mpr (mem_box_norm.mp hd)
  rw [cut, min_eq_right (by linarith), max_eq_left zero_le_one]

theorem cut_zero (hm : 0 < m) (hd : d ∉ box (2 * m)) : cut m d = 0 := by
  have h : (2 * (m : ℝ)) < ‖d‖ := by
    simpa only [mem_box_norm, Nat.cast_mul, Nat.cast_ofNat, not_le] using hd
  have hd' := (lt_div_iff₀ (Nat.cast_pos (α := ℝ) |>.mpr hm)).mpr h
  exact max_eq_right ((min_le_left _ _).trans (sub_nonpos.mpr hd'.le))

theorem axis_norm (i : Fin 3) : ‖axis i‖ ≤ 1 := by
  simpa only [mem_box_norm, Nat.cast_one] using step_mem i

theorem neighbors (d : Site) (i : Fin 3) : ‖d + axis i - (d - axis i)‖ ≤ 2 := by
  rw [show d + axis i - (d - axis i) = axis i + axis i by abel]
  exact (norm_add_le _ _).trans (by linarith [axis_norm i])

theorem cut_difference (m : ℕ) (d : Site) (i : Fin 3) :
    |cut m (d + axis i) - cut m (d - axis i)| ≤ 2 / m := by
  refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans
    (max_le ?_ ?_))
  · rw [sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m),
      abs_sub_comm]
    exact div_le_div_of_nonneg_right ((abs_norm_sub_norm_le _ _).trans (neighbors d i))
      (Nat.cast_nonneg _)
  · simp; positivity

theorem inactive (hm : 0 < m) (hd : d ∉ box (2 * m + 1)) (i : Fin 3) :
    cut m (d + axis i) = 0 ∧ cut m (d - axis i) = 0 := by
  constructor
  · exact cut_zero hm fun h => hd (by
      simpa only [add_neg_cancel_right] using
        Displacement.add_mem h (negative_mem i))
  · exact cut_zero hm fun h => hd (by simpa only [sub_add_cancel] using Displacement.add_mem h (step_mem i))

theorem flux_abs (hm : 0 < m) (i : Fin 3) (d : Site) :
    |flux m i d| ≤ 2 * (m : ℝ) := by
  by_cases hd : d ∈ box (2 * m)
  · have h := (norm_le_pi_norm d i).trans (mem_box_norm.mp hd)
    rw [flux, abs_mul, abs_of_nonneg (cut_nonneg m d)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (cut_le m d)).trans (by simpa [Int.norm_eq_abs] using h)
  · rw [flux, cut_zero hm hd, zero_mul, abs_zero]
    positivity

theorem flux_difference (hm : 0 < m) (d : Site) (i : Fin 3) :
    |flux m i (d + axis i) - flux m i (d - axis i)| ≤ 8 := by
  by_cases hd : d ∈ box (2 * m + 1)
  · have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
    have h₁ : 1 ≤ (m : ℝ) := by exact_mod_cast hm
    have hu : |(d i : ℝ)| ≤ 2 * (m : ℝ) + 1 := by
      simpa [Int.norm_eq_abs] using (norm_le_pi_norm d i).trans (mem_box_norm.mp hd)
    let u := cut m (d + axis i)
    let v := cut m (d - axis i)
    have he : flux m i (d + axis i) - flux m i (d - axis i) =
        (u - v) * (d i : ℝ) + (u + v) := by
      simp only [flux, Pi.add_apply, Pi.sub_apply, Int.cast_add, Int.cast_sub, step_self,
        Int.cast_one, u, v]
      ring
    have hv : |u + v| ≤ 2 := by
      rw [abs_of_nonneg (add_nonneg (cut_nonneg _ _) (cut_nonneg _ _))]
      exact (add_le_add (cut_le _ _) (cut_le _ _)).trans_eq (by norm_num)
    rw [he]
    refine (abs_add_le _ _).trans ((add_le_add ?_ hv).trans (by norm_num : (6 : ℝ) + 2 ≤ 8))
    rw [abs_mul]
    exact (mul_le_mul (cut_difference m d i) (hu.trans (by linarith : 2 * (m : ℝ) + 1 ≤ 3 * m))
      (abs_nonneg _) (by positivity)).trans_eq (by field_simp; ring)
  · obtain ⟨h₁,h₂⟩ := inactive hm hd i
    simp [flux, h₁, h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact
end

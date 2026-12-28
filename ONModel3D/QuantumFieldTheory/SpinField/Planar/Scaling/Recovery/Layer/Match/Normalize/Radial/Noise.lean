module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Radial.Bound
import Mathlib.Tactic.Linarith

/-! A displaced signal can lose its auxiliary energy only if
the original energy was inaccurate or the displacement was large.
The estimate has no dependence on the number of probes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Radial

variable {I J : Type} [Fintype I] [Fintype J]

theorem move_square (x y : Slot I J → ℝ) (i : Slot I J) :
    x i ^ 2 ≤ 2*y i ^ 2 + 2*‖y-x‖^2 := by
  have h := norm_le_pi_norm (y-x) i
  rw [Pi.sub_apply,Real.norm_eq_abs] at h
  have he := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at he
  linarith only [he,sq_nonneg (x i-2*y i)]

variable {x y : Slot I J → ℝ}

theorem main_move (x y : Slot I J → ℝ) :
    ‖main y‖^2 ≤ 2 * power x + 2 * ‖y-x‖^2 := by
  have hp := power_nonneg x
  have h : 0 ≤ 2 * power x + 2 * ‖y-x‖^2 := by positivity
  rw [← Real.le_sqrt (norm_nonneg _) h]
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
  rw [Real.norm_eq_abs,Real.le_sqrt (abs_nonneg _) h,sq_abs]
  have hm := move_square y x (.inl i)
  rw [norm_sub_rev] at hm
  exact hm.trans (add_le_add (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun j => main x j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) zero_le_two) le_rfl)

theorem energy_move (x y : Slot I J → ℝ) :
    energy x ≤ 2 * energy y + 2 * ‖y-x‖^2 := by
  by_cases hn : Fintype.card J = 0
  · simp [energy,hn]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => move_square x y (.inr (i,j))))
  have hj : 0 < (Fintype.card J:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hh
  rw [energy,energy,div_le_iff₀ (by positivity),add_mul,mul_assoc,
    div_mul_cancel₀ _ (by positivity)]
  linarith only [hh]

theorem rare (hq : energy y < 1/4) (x : Slot I J → ℝ) :
    1 ≤ 16 * ((energy x-1)^2 + ‖y-x‖^2) := by
  by_cases he : energy x ≤ 3/4
  · nlinarith only [he,sq_nonneg ‖y-x‖]
  linarith only [energy_move x y,hq,he,sq_nonneg (energy x-1)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Radial

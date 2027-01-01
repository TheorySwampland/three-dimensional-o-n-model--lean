module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Body
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Raw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The spatial cutoff stays away from the origin even
when the curvature changes with the logarithmic depth. This
gives the separation needed at the pole of the sensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Motion
open scoped Topology

variable {s n h : ℝ} {x q : Point 2}

theorem chord_upper (q : Point 2) : Equator.Quiet.Sphere.chord 0 q / 4 ≤ ‖q‖^2 := by
  rw [chord_origin]
  have hi := div_le_self (sq_nonneg (radius q)) (le_add_of_nonneg_right (quadratic_nonneg q))
  exact (div_le_div_of_nonneg_right hi (by norm_num : (0:ℝ) ≤ 4)).trans (quadratic_norm q)

theorem active_gap (hn : 0 ≤ n) (hh : h ≤ exp (-n)) (hq : Cap.window n q ≠ 0) :
    h < ‖q‖ := by
  have hi := left_ne_zero_of_mul (show Cap.gate n _ * Cap.gate n _ ≠ 0 from hq)
  have hs := lt_of_not_ge (fun he => hi (Cap.gate_zero he))
  apply hh.trans_lt
  rw [← sq_lt_sq₀ (exp_pos _).le (norm_nonneg _)]
  rw [pow_two (exp (-n))]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (exp_pos _).le (exp_le_one_iff.mpr (neg_nonpos.mpr hn)))
    (hs.trans_le (chord_upper q))

theorem active_positive (hx : Cap.window n (atPoint s x) ≠ 0) : 0 < s := by
  by_contra! hs
  rw [atPoint,sqrt_eq_zero_of_nonpos hs,neg_zero,zero_smul] at hx
  exact hx (Cap.window_center n).eq_of_nhds

theorem gap_of_rate {M b_x b_h : ℝ} (hM : 0 ≤ M) (hx : 0 ≤ b_x) (hh : b_x ≤ b_h) :
    0 ≤ b_x*M ∧ exp (-(b_h*M)) ≤ exp (-(b_x*M)) :=
  ⟨mul_nonneg hx hM,exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hh hM))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end

module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Response
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Mode
import Mathlib.Tactic

/-! Uniform estimates for a time circle whose scaled frequency is at least one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Real Filter Set
open scoped Topology

variable {s u v t : ℝ} {r : ℕ}

theorem frequency_small (hs : 1 ≤ s) (hu : 1 ≤ √u) :
    Real.exp (-s * √u) ≤ 1/2 := by
  have h := one_le_mul_of_one_le_of_one_le hs hu
  rw [neg_mul, Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le zero_lt_two
    (by linarith only [h, Real.add_one_le_exp (s * √u)])

theorem response_nonneg (hs : 0 < s) (hu : 0 < u) : 0 ≤ response s u := by
  have h : 0 < 1 - Real.exp (-s * √u) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by rw [neg_mul]; exact neg_neg_of_pos (by positivity)))
  unfold response
  positivity

theorem response_le (hs : 1 ≤ s) (hu : 1 ≤ √u) :
    response s u ≤ 2*s*Real.exp (-s * √u) / √u := by
  have h := frequency_small hs hu
  have hp : 0 < 1 - Real.exp (-s * √u) := by linarith
  have hs' : 0 < s := zero_lt_one.trans_le hs
  have hu' : 0 < √u := zero_lt_one.trans_le hu
  rw [response, div_le_div_iff₀ (by positivity) hu']
  have he : 1 ≤ 2*(1 - Real.exp (-s * √u)) := by linarith
  linarith only [mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ s * Real.exp (-s * √u) * √u)]

theorem response_exp (hs : 1 ≤ s) (hu : 1 ≤ √u) :
    response s u ≤ 2*s*Real.exp (-s * √u) := by
  have := zero_lt_one.trans_le hs
  exact (response_le hs hu).trans (div_le_self (by positivity) hu)

theorem log_decay (hs : 1 ≤ s) (hu : 1 ≤ √u) :
    ‖Real.log (1 - Real.exp (-s * √u))‖ ≤ 2*Real.exp (-s * √u) := by
  have h := log_bound (Real.exp_pos _).le (frequency_small hs hu) (by norm_num)
  norm_num at h ⊢
  exact h

theorem row_decay (hs : 1 ≤ s) (hu : 1 ≤ √u) :
    row s u ≤ 3*s / (√u)^3 := by
  have hs' : 0 < s := zero_lt_one.trans_le hs
  have hu' : 0 < u := zero_lt_one.trans_le (Real.one_le_sqrt.mp hu)
  have hu'' := Real.sqrt_pos.mpr hu'
  have hu₁ := (response_le hs hu).trans
    (div_le_div_of_nonneg_right (mul_le_of_le_one_right
      (by positivity : 0 ≤ 2*s) ((frequency_small hs hu).trans (by norm_num))) hu''.le)
  refine (row_le hs' hu').trans ((mul_le_mul_of_nonneg_right (add_le_add_right hu₁ _)
    (by positivity : 0 ≤ 1/u)).trans ?_)
  rw [pow_succ, Real.sq_sqrt hu'.le]
  field_simp
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end

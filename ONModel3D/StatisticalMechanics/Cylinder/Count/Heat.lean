module

public import ONModel3D.StatisticalMechanics.Cylinder.Count.Coordinate
import Mathlib.Tactic.Ring

/-! Positive integer heat traces become power sums after removing the scalar Casimir displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Count

open Set Filter

variable {N d L : ℕ+} {β ρ c lead : ℝ} {R : Action N d} {p : Option Momentum}
variable {u v A M ε : ℝ}

variable {a y : ℝ} {r : ℕ}

theorem actual_power (ρ c : ℝ)
    (h : HasSum (fun E : ℝ => (Module.finrank ℂ (copies β lead L R p {E}) : ℝ) *
      Real.exp (-(r : ℝ) * L.val * E)) a) :
    HasSum (fun E => ((actual β ρ lead c L R p).m E : ℝ) * (actual β ρ lead c L R p).x E ^ r)
      (Real.exp ((r : ℝ) * shift ρ c L) * a) := by
  refine (h.mul_left _).congr_fun fun E => ?_
  simp only [actual, ← Real.exp_natCast_mul]
  rw [mul_left_comm (Real.exp _), ← Real.exp_add]
  congr 2
  ring

theorem model_power
    (h : HasSum (fun a : {a : Occupation // MatchesMomentum p a} =>
      (multiplicity R a.val : ℝ) * Real.exp (-(r : ℝ) * frequency a.val)) y) :
    HasSum (fun a => ((model R p).m a : ℝ) * (model R p).x a ^ r) y := by
  refine h.congr_fun fun a => ?_
  simp only [model, ← Real.exp_natCast_mul, neg_mul, mul_neg]

theorem scale_error {z : ℝ} (h : |a - Real.exp (-z) * y| < ε) :
    |Real.exp z * a - y| < Real.exp z * ε := by
  have ht := mul_lt_mul_of_pos_left h (Real.exp_pos z)
  rwa [← abs_of_pos (Real.exp_pos z), ← abs_mul, mul_sub, ← mul_assoc, ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, one_mul, abs_of_pos (Real.exp_pos z)] at ht

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Count
end

module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Merge.Charge

/-! A biased conserved current has an ordinary factorial weight times
a scalar depending only on the signed net flow. Two independent half
biases give the bias of the first color after changing coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Merge

open PhaseDiagram Finset
open Five.Angular (Flow atom character tip)
open Arrow (net)

variable {V E : Type} [Fintype E]

def shift (t : E → ℝ) (m : E → ℤ) := ∑ e, (m e : ℝ) * (-t e)

open scoped Classical in
def tilt (u v : E → V) (t : E → ℝ) (m : E → ℤ) :=
  if charge u v m = 1 then Real.exp (shift t m) else 0

theorem shift_zero (m : E → ℤ) : shift 0 m = 0 := by simp [shift]

theorem shift_half (t : E → ℝ) (m n : E → ℤ) :
    shift (fun e => t e / 2) (m+n) + shift (fun e => t e / 2) (m-n) = shift t m := by
  rw [shift, shift, shift, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [Pi.add_apply, Pi.sub_apply, Int.cast_add, Int.cast_sub]
  ring

open scoped Classical in
theorem tilt_mul (u v : E → V) (s t : E → ℝ) (m n : E → ℤ) :
    tilt u v s m * tilt u v t n =
      if charge u v m = 1 ∧ charge u v n = 1 then Real.exp (shift s m + shift t n) else 0 := by
  classical
  by_cases hm : charge u v m = 1 <;> by_cases hn : charge u v n = 1 <;>
    simp [tilt, hm, hn, Real.exp_add]

theorem tilt_half (u v : E → V) (t : E → ℝ) (m n : E → ℤ) :
    tilt u v (fun e => t e / 2) (m+n) * tilt u v (fun e => t e / 2) (m-n) =
      tilt u v t m * tilt u v 0 n := by
  classical
  rw [tilt_mul, tilt_mul, shift_half, shift_zero, add_zero]
  exact if_congr (balance u v m n) rfl rfl

theorem biased_weight (J t : E → ℝ) (m : Flow E) :
    XY.Current.weight (Five.Angular.rate J t) m =
      XY.Current.weight (XY.Current.rate J) m * Real.exp (shift t (net m)) := by
  rw [XY.Current.weight, XY.Current.weight, Fintype.prod_prod_type,
    Fintype.prod_prod_type, shift, Real.exp_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  simp only [Fintype.prod_bool, Five.Angular.rate, XY.Current.rate, Five.Angular.bias,
    Bool.false_eq_true, ↓reduceIte, net, Int.cast_sub, Int.cast_natCast, mul_pow]
  rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, sub_mul, sub_eq_add_neg, ← neg_mul, neg_mul_neg,
    Real.exp_add]
  ring

theorem atom_eq (u v : E → V) (J t : E → ℝ) (m : Flow E) :
    atom u v J t m = XY.Current.weight (XY.Current.rate J) m * tilt u v t (net m) := by
  classical
  simp only [atom, XY.Current.sector, one_mul, character_net, biased_weight, tilt,
    mul_ite, mul_zero]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Merge
end

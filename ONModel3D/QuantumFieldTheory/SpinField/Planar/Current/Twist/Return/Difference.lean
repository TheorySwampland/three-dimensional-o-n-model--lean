module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Pair

/-! A difference of two products removes all continuations through
the field vertex. Its source is the squared unnormalized charge at
the root. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return

open StatisticalMechanics PhaseDiagram
open NonGaussian.Bridge Sector
open XY (evaluation coefficient)
open XY.Current (ratePower monomial)

variable {V E : Type} [Fintype V] [Fintype E] (g : NonGaussian.Bridge.Graph V E)

variable [DecidableEq V]

def difference (o i : V) (A : V → ℤ) (x : V) (q : V → ℝ) :=
  pair g (A + unit x - unit i) A x i q - pair g (A + unit x - unit o) (A - unit i + unit o) x i q

theorem continuous_difference (o i : V) (A : V → ℤ) (x : V) :
    Continuous (difference g o i A x) :=
  (continuous_pair g _ _ _ _).sub (continuous_pair g _ _ _ _)

theorem difference_self (o i : V) (A : V → ℤ) {q : V → ℝ} (hq : 0 ≤ q i) :
    difference g o i A i q =
      q i * (value g A q ^ 2 - value g (A+unit i-unit o) q * value g (A-unit i+unit o) q) := by
  rw [difference,add_sub_cancel_right,pair,pair,base,Real.mul_self_sqrt hq,mul_sub,sq]

theorem difference_ghost (o i : V) (A : V → ℤ) (q : V → ℝ) :
    difference g o i A o q = 0 := by
  rw [difference,show A + unit o - unit i = A - unit i + unit o by abel,
    add_sub_cancel_right,pair,pair,mul_comm (value g _ q) (value g A q),sub_self]

theorem exchange_sub (o i : V) (A : V → ℤ) (x : V) (q : V → ℝ) :
    exchange g (A + unit x - unit i) A x i q - exchange g (A + unit x - unit o) (A - unit i + unit o) x i q =
      ∑ y, g.jump x y * (difference g o i A y q + difference g o i (A + unit x - unit y) y q) := by
  rw [exchange,exchange,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [difference,difference,sub_add_cancel,show A + unit x - unit i - unit x + unit y =
    A + unit y - unit i by abel,show A + unit x - unit o - unit x + unit y =
      A + unit y - unit o by abel,
    show A - unit i + unit o + unit x - unit y = A + unit x - unit y - unit i + unit o by abel]
  ring

theorem difference_deriv (o i : V) (A : V → ℤ) (x : V) (ho : x ≠ o) {q : V → ℝ} (hq : ∀ y, 0 < q y) :
    HasDerivAt (fun t => difference g o i A x (Function.update q x t))
      ((if x = i then value g A q ^ 2 else 0) +
        ∑ y, g.jump x y * (difference g o i A y q + difference g o i (A + unit x - unit y) y q))
      (q x) := by
  have hd := (pair_deriv g (A + unit x - unit i) A x i hq).fun_sub
    (pair_deriv g (A + unit x - unit o) (A - unit i + unit o) x i hq)
  refine hd.congr_deriv ?_
  rw [← exchange_sub]
  simp only [Pi.add_apply,Pi.sub_apply,Int.cast_add,Int.cast_sub,
    show unit x x = 1 by simp [unit],show unit o x = 0 by simp [unit,ho],Int.cast_one,Int.cast_zero]
  by_cases hx : x = i
  · subst x
    have he : pair g (A + unit i - unit i) A i i q = q i * value g A q ^ 2 := by
      rw [add_sub_cancel_right,pair,base,Real.mul_self_sqrt (hq i).le,sq]
    rw [he,ite_eq_left rfl,show unit i i = 1 by simp [unit],Int.cast_one]
    have ht := hq i
    field_simp
    ring
  · rw [ite_eq_right hx,show unit i x = 0 by simp [unit,hx],Int.cast_zero]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return
end

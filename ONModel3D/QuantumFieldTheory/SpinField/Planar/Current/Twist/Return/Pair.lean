module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Current

/-! One moving endpoint in the sum direction. The removed edge
has two choices of physical layer, giving two different updates
of the residual charges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return

open StatisticalMechanics PhaseDiagram
open NonGaussian.Bridge Sector
open XY (evaluation coefficient)
open XY.Current (ratePower monomial)

variable {V E : Type} [Fintype V] [Fintype E] (g : NonGaussian.Bridge.Graph V E)

def base (x i : V) (q : V → ℝ) : ℝ := Real.sqrt (q x) * Real.sqrt (q i)

def pair (A B : V → ℤ) (x i : V) (q : V → ℝ) : ℝ :=
  base x i q * (value g A q * value g B q)

theorem continuous_pair (A B : V → ℤ) (x i : V) : Continuous (pair g A B x i) :=
  ((continuous_apply x).sqrt.mul (continuous_apply i).sqrt).mul
    ((continuous_value _ _).mul (continuous_value _ _))

variable [DecidableEq V]

def exchange (A B : V → ℤ) (x i : V) (q : V → ℝ) : ℝ :=
  ∑ y, g.jump x y * (pair g (A - unit x + unit y) B y i q +
    pair g A (B + unit x - unit y) y i q)

omit [Fintype V] in
theorem base_deriv (x i : V) {q : V → ℝ} (hx : 0 < q x) :
    HasDerivAt (fun t => base x i (Function.update q x t))
      ((1 + (unit i x : ℝ)) * base x i q / (2 * q x)) (q x) := by
  by_cases hi : x = i
  · subst i
    have he : base x x q = q x := Real.mul_self_sqrt hx.le
    rw [he,unit,Pi.single_eq_same,Int.cast_one]
    refine ((hasDerivAt_id' (q x)).congr_deriv ?_).congr_of_eventuallyEq ?_
    · field_simp
      norm_num
    · filter_upwards [lt_mem_nhds hx] with u hu
      simp only [base,Function.update_self,Real.mul_self_sqrt hu.le]
  · simp only [base,Function.update_self,Function.update_of_ne (Ne.symm hi),
      unit,Pi.single_eq_of_ne hi,Int.cast_zero,add_zero,one_mul]
    have hd := (sqrt_power 1 hx).mul_const (Real.sqrt (q i))
    simp only [pow_one,Nat.cast_one,one_mul] at hd
    refine hd.congr_deriv ?_
    ring

theorem exchange_eq (A B : V → ℤ) (x i : V) {q : V → ℝ} (hx : 0 ≤ q x) :
    base x i q * (current g A x q * value g B q + value g A q * current g (-B) x q) =
      q x * exchange g A B x i q := by
  unfold current exchange
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [show -B - unit x + unit y = -(B + unit x - unit y) by abel,value_neg]
  unfold pair base
  conv_rhs => rw [← Real.sq_sqrt hx]
  ring

theorem pair_deriv (A B : V → ℤ) (x i : V) {q : V → ℝ} (hq : ∀ y, 0 < q y) :
    HasDerivAt (fun t => pair g A B x i (Function.update q x t))
      ((1 + (unit i x : ℝ) - (A x : ℝ) + (B x : ℝ)) * pair g A B x i q / (2 * q x) +
        exchange g A B x i q) (q x) := by
  have h := (base_deriv x i (hq x)).fun_mul
    ((current_deriv g A x hq).fun_mul (reverse_deriv g B x hq))
  refine h.congr_deriv ?_
  rw [Function.update_eq_self]
  have he := exchange_eq g A B x i (hq x).le
  rw [pair]
  have ht := hq x
  field_simp
  linarith only [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return
end

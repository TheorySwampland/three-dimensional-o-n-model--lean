module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite differences interpolate the translated heat coefficients on
integer positions and control the interpolant in a complex neighborhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Axial

open Finset

/-- The falling factorial divided by its degree factorial. -/
def newtonBasis (l : ℕ) (z : ℂ) : ℂ :=
  (∏ i ∈ range l, (z - (i : ℂ))) / (l.factorial : ℂ)

private theorem basis_nat (j l : ℕ) : newtonBasis l (j : ℂ) = (j.choose l : ℂ) := by
  by_cases hl : l ≤ j
  · have hp : (∏ i ∈ range l, ((j : ℂ) - (i : ℂ))) = (j.descFactorial l : ℂ) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      exact prod_congr rfl fun i hi =>
        (Nat.cast_sub ((Nat.le_of_lt (mem_range.mp hi)).trans hl)).symm
    have hfact : (l.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr l.factorial_ne_zero
    rw [newtonBasis, hp, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, div_eq_iff hfact, mul_comm]
  · have hlt := lt_of_not_ge hl
    rw [newtonBasis, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero,
      prod_eq_zero (mem_range.mpr hlt) (sub_self (j : ℂ)), zero_div]

private theorem basis_entire (l : ℕ) : Differentiable ℂ (newtonBasis l) := by
  unfold newtonBasis
  have hp : Differentiable ℂ (fun z : ℂ => ∏ i ∈ range l, (z - (i : ℂ))) :=
    Differentiable.fun_finsetProd (f := fun (i : ℕ) (z : ℂ) => z - (i : ℂ))
      fun i _ => differentiable_id.sub_const (i : ℂ)
  exact hp.div_const _

private theorem basis_bound (z : ℂ) {l m : ℕ} (hl : l ≤ m) :
    ‖newtonBasis l z‖ ≤ (‖z‖ + (m : ℝ)) ^ l / (l.factorial : ℝ) := by
  rw [newtonBasis, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  calc
    _ ≤ ∏ i ∈ range l, ‖z - (i : ℂ)‖ := Finset.norm_prod_le _ _
    _ ≤ ∏ _i ∈ range l, (‖z‖ + (m : ℝ)) := by
      refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i hi => ?_
      have him : i ≤ m := (Nat.le_of_lt (mem_range.mp hi)).trans hl
      have hb : ‖z - (i : ℂ)‖ ≤ ‖z‖ + (i : ℝ) := by
        simpa only [Complex.norm_natCast] using norm_sub_le z (i : ℂ)
      exact hb.trans (add_le_add_right (Nat.cast_le.mpr him) ‖z‖)
    _ = _ := by simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The degree-`m` Newton interpolant of the coefficients of `V ^ j * A ^ k`. -/
def newton (A V : E →L[ℂ] E) (x y : E) (k m : ℕ) (z : ℂ) : ℂ :=
  ∑ l ∈ range (m + 1), newtonBasis l z * inner ℂ x (((V - 1) ^ l * A ^ k) y)

theorem newton_entire (A V : E →L[ℂ] E) (x y : E) (k m : ℕ) :
    Differentiable ℂ (newton A V x y k m) := by
  unfold newton
  convert (Differentiable.sum (u := range (m + 1))
    fun l _ => (basis_entire l).mul_const (inner ℂ x (((V - 1) ^ l * A ^ k) y))) using 1
  funext z
  rw [Finset.sum_apply]

theorem newton_nat (A V : E →L[ℂ] E) (x y : E) (k m : ℕ) {j : ℕ} (hj : j ≤ m) :
    newton A V x y k m (j : ℂ) = inner ℂ x ((V ^ j) ((A ^ k) y)) := by
  have hp := (Commute.one_right (V - 1)).add_pow j
  simp only [sub_add_cancel, one_pow, mul_one] at hp
  calc
    _ = ∑ l ∈ range (m + 1), (j.choose l : ℂ) * inner ℂ x (((V - 1) ^ l * A ^ k) y) := by
      simp only [newton, basis_nat]
    _ = ∑ l ∈ range (j + 1), (j.choose l : ℂ) * inner ℂ x (((V - 1) ^ l * A ^ k) y) := by
      symm
      refine sum_subset (range_mono (Nat.succ_le_succ hj)) fun l _ hl => ?_
      have hlt : j < l := by simpa only [mem_range, not_lt, Nat.succ_le_iff] using hl
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
    _ = _ := by
      rw [hp, sum_apply, inner_sum]
      refine sum_congr rfl fun l _ => ?_
      simp only [mul_apply_eq_comp, ContinuousLinearMap.natCast_apply,
        ← Nat.cast_smul_eq_nsmul ℂ, map_smul, inner_smul_right]

theorem newton_bound (A V : E →L[ℂ] E) (x y : E) (k m : ℕ) {C : ℝ} (hC : 0 < C)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h0 : ‖A ^ k‖ ≤ 1)
    (hd : ∀ l : ℕ, 0 < l → l ≤ m → ‖(V - 1) ^ l * A ^ k‖ ≤ (C * (l : ℝ)) ^ l)
    {z : ℂ} (hz : 6 * C * (‖z‖ + (m : ℝ)) ≤ 1) :
    ‖newton A V x y k m z‖ ≤ 2 := by
  let d := ‖z‖ + (m : ℝ)
  have hinner (T : E →L[ℂ] E) : ‖inner ℂ x (T y)‖ ≤ ‖T‖ := calc
    _ ≤ ‖x‖ * ‖T y‖ := norm_inner_le_norm _ _
    _ ≤ ‖T y‖ := mul_le_of_le_one_left (norm_nonneg _) hx
    _ ≤ ‖T‖ * ‖y‖ := T.le_opNorm y
    _ ≤ ‖T‖ := mul_le_of_le_one_right (norm_nonneg _) hy
  have hterm (l : ℕ) (hl : l ∈ range (m + 1)) :
      ‖newtonBasis l z * inner ℂ x (((V - 1) ^ l * A ^ k) y)‖ ≤ ((1 : ℝ) / 2) ^ l := by
    by_cases hzero : l = 0
    · subst l
      simpa [newtonBasis] using (hinner (A ^ k)).trans h0
    have hlm : l ≤ m := Nat.le_of_lt_succ (mem_range.mp hl)
    have hfact : (l : ℝ) ^ l / (l.factorial : ℝ) ≤ 3 ^ l := calc
      _ ≤ Real.exp (l : ℝ) := Real.pow_div_factorial_le_exp (l : ℝ) (Nat.cast_nonneg _) l
      _ = (Real.exp 1) ^ l := by rw [← Real.exp_natCast_mul, mul_one]
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le l
    rw [norm_mul]
    calc
      _ ≤ (d ^ l / (l.factorial : ℝ)) * (C * (l : ℝ)) ^ l :=
        mul_le_mul (basis_bound z hlm) ((hinner _).trans (hd l (Nat.pos_of_ne_zero hzero) hlm))
          (norm_nonneg _) (by positivity)
      _ = (d * C) ^ l * ((l : ℝ) ^ l / (l.factorial : ℝ)) := by
        simp only [mul_pow]
        ring
      _ ≤ (d * C) ^ l * 3 ^ l := mul_le_mul_of_nonneg_left hfact (by positivity)
      _ = (3 * C * d) ^ l := by rw [← mul_pow]; congr 1; ring
      _ ≤ ((1 : ℝ) / 2) ^ l := pow_le_pow_left₀ (by positivity) (by linarith only [hz]) l
  calc
    _ ≤ ∑ l ∈ range (m + 1), ‖newtonBasis l z * inner ℂ x (((V - 1) ^ l * A ^ k) y)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ l ∈ range (m + 1), ((1 : ℝ) / 2) ^ l := sum_le_sum hterm
    _ ≤ 2 := sum_geometric_two_le (m + 1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Axial
end

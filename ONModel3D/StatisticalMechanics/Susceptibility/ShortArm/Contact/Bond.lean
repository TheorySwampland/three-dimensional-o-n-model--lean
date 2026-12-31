module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Contact.Positive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A closed edge contributes a constant independent of both signs.
An open edge contributes a nonnegative multiple of one plus the sign
product. The formulas remain valid at zero amplitude. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Contact

open FixedCenter.Large.Sign (unit unit_eq)
open Real (exp)

variable {I : Type} [Fintype I] [DecidableEq I] {β x y : ℝ}

private theorem factor (hx : 0 ≤ x) (hy : 0 ≤ y) (β : ℝ) (a b : ℤˣ)
    (P : Prop) [Decidable P] :
    let d := (unit a * x) * (unit b * y)
    let q := 1 - Real.exp (-(2*β*max d 0))
    Real.exp (β*d) * (if P then q else 1-q) =
      if P then (Real.exp (β*(x*y)) - Real.exp (-(β*(x*y)))) / 2 * (1 + unit a * unit b)
      else Real.exp (-(β*(x*y))) := by
  have hp : 0 ≤ x*y := mul_nonneg hx hy
  have hu : unit a * unit b = 1 ∨ unit a * unit b = -1 := by
    rcases unit_eq a with h|h <;> rcases unit_eq b with g|g <;> simp [h,g]
  dsimp only
  rw [mul_mul_mul_comm]
  rcases hu with h|h
  · rw [h,one_mul,max_eq_left hp]
    have he : Real.exp (β*(x*y)) * Real.exp (-(2*β*(x*y))) = Real.exp (-(β*(x*y))) := by
      rw [← Real.exp_add]
      exact congrArg Real.exp (by ring)
    split <;> linarith only [he]
  · rw [h,neg_one_mul,max_eq_right (neg_nonpos.mpr hp),mul_zero,neg_zero,Real.exp_zero,mul_neg]
    split <;> ring

theorem Positive.bond (hβ : 0 ≤ β) (hx : 0 ≤ x) (hy : 0 ≤ y) (i j : I)
    (P : Prop) [Decidable P] :
    Positive (fun s =>
      let d := (unit (s i) * x) * (unit (s j) * y)
      let q := 1 - Real.exp (-(2*β*max d 0))
      Real.exp (β*d) * (if P then q else 1-q)) := by
  simp_rw [factor hx hy β _ _ P]
  by_cases hp : P
  · simp only [ite_eq_left hp]
    have hu := mul_nonneg hβ (mul_nonneg hx hy)
    have he : 0 ≤ (Real.exp (β*(x*y)) - Real.exp (-(β*(x*y)))) / 2 :=
      div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr ((neg_nonpos.mpr hu).trans hu))) zero_le_two
    exact (Positive.const he).mul ((Positive.const zero_le_one).add
      ((Positive.single i).mul (Positive.single j)))
  simp only [ite_eq_right hp]
  exact Positive.const (Real.exp_pos _).le

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Contact

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Array
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An exponential gain after all eight coefficient sums -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab

open Frequency

/-- The relative sampling radius is chosen once, before shrinking the
slope of the polynomial degree versus the lattice scale. -/
def fraction : ℝ := Real.exp (-4000)

theorem fraction_pos : 0 < fraction := Real.exp_pos _

theorem fraction_le : fraction ≤ 1/2 := by
  unfold fraction
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) ((show (2:ℝ) ≤ 4000+1 by norm_num).trans
    (Real.add_one_le_exp 4000))

private theorem weight_exp {m : ℕ} (hm : 8*(mass+1) ≤ m) :
    weight m ≤ Real.exp (310*m) := by
  have h : 8*(mass+1) ≤ Real.exp m :=
    (hm.trans (le_add_of_nonneg_right zero_le_one)).trans (Real.add_one_le_exp m)
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

private theorem extrapolate_exp {m : ℕ} (hm : 1 ≤ m) :
    (3:ℝ)^(2*m+2) ≤ Real.exp (8*m) := by
  have h : (3:ℝ) ≤ Real.exp 2 := by linarith only [Real.add_one_le_exp 2]
  refine (pow_le_pow_left₀ (by norm_num) h (2*m+2)).trans ?_
  rw [← Real.exp_natCast_mul]
  apply Real.exp_le_exp.mpr
  have h₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
  push_cast
  linarith only [h₁]

private theorem residual_exp {m : ℕ} (hm : 1 ≤ m) :
    2 * Real.exp m * fraction^(m+1) ≤ Real.exp (-3998*m) := by
  have h₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h₂ : 2 ≤ Real.exp m := by linarith only [h₁,Real.add_one_le_exp m]
  unfold fraction
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le) (by positivity)).trans ?_
  rw [← Real.exp_add, ← Real.exp_natCast_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  push_cast
  linarith only [h₁]

theorem array_decay (odd : Bool) (m : ℕ) (hm : 8*(mass+1) ≤ m)
    (F : (Fin 7 → ℤ) → ℤ → ℤ → ℤ → ℂ)
    (hx : ∀ a, Inside m a → ∀ j : ℤ, j.natAbs ≤ 100*m →
      Samples (2*m) (Real.exp m) fraction (fun k => F a k 0 j))
    (hy : ∀ a, Inside m a → ∀ k : ℕ, m ≤ k → k ≤ 2*m →
      ∀ j : ℤ, j.natAbs ≤ 100*m →
        Samples (2*m) (Real.exp m) fraction (fun l => F a k l j))
    (ht : ∀ a, Inside m a → ∀ k : ℕ, m ≤ k → k ≤ 2*m →
      ∀ l : ℕ, m ≤ l → l ≤ 2*m →
        Samples (100*m) (Real.exp m) fraction (F a k l)) :
    ‖sample odd m 7 (fun a => signed odd m (F a 0 0))‖ ≤ Real.exp (-1502*m) := by
  have hm' : 1 ≤ m := by
    have h : (1:ℝ) ≤ m := by linarith only [hm,mass_pos]
    exact_mod_cast h
  have hw := weight_exp hm
  have he := extrapolate_exp hm'
  have hr := residual_exp hm'
  have hw₀ := weight_pos m
  have hf := fraction_pos
  refine (array_le odd m F (Real.exp_pos _).le fraction_pos.le fraction_le hx hy ht).trans ?_
  have ht₁ := mul_le_mul hw hr (by positivity) (Real.exp_pos _).le
  have ht₂ := mul_le_mul he ht₁ (by positivity) (Real.exp_pos _).le
  have ht₃ := mul_le_mul he ht₂ (by positivity) (Real.exp_pos _).le
  refine (mul_le_mul (pow_le_pow_left₀ hw₀.le hw 7) ht₃ (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  apply le_of_eq
  congr 1
  norm_num
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab
end

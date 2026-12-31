module

public import ONModel3D.StatisticalMechanics.Cylinder.Multiplier.Transform
import Mathlib.Tactic

/-! The linear correction in the block sum centers the longitudinal spin before averaging. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Multiplier

open Shape
open scoped ComplexConjugate
open Finset
open Typical (cube cube_nonempty)
open FixedCenter.Large (prismMap)
open QuantumFieldTheory.SpinField.Critical.Activation (total)

variable {N L : ℕ+} {β ρ m t : ℝ} {r : ℕ} [NeZero r] {n : ℕ}

theorem sum_smooth (hn : 0 < n) (f : Box L r → ℝ) :
    ∑ x, smooth n f x = ∑ x, f x := by
  have hc : 0 < ((cube n).card : ℝ) := by
    exact_mod_cast card_pos.mpr (cube_nonempty hn)
  have hs (y : Box L r) : ∑ x, f (x+y) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight y) f
  simp only [smooth, ← Finset.mul_sum]
  rw [sum_comm]
  simp only [hs, sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hc.ne']

omit [NeZero r] in
theorem smooth_sub (hn : 0 < n) (f : Box L r → ℝ) (a : ℝ) (x : Box L r) :
    smooth n (fun y => f y - a) x = smooth n f x - a := by
  have hc : 0 < ((cube n).card : ℝ) := by
    exact_mod_cast card_pos.mpr (cube_nonempty hn)
  simp only [smooth, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_sub,
    inv_mul_cancel_left₀ hc.ne']

theorem centered_square (hn : 0 < n) (f : Box L r → ℝ) (a : ℝ) :
    ∑ x, smooth n (fun y => f y - a) x ^ 2 =
      (∑ x, smooth n f x ^ 2) - 2 * a * (∑ x, f x) + volume L r * a ^ 2 := by
  have h (u : ℝ) : (u - a) ^ 2 = u ^ 2 - 2 * a * u + a ^ 2 := by ring
  simp only [smooth_sub hn, h, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum,
    sum_smooth hn, sum_const, card_univ, nsmul_eq_mul, card_period, volume]

theorem U_sum (N L : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] (t : ℝ) (hn : 0 < n) :
    U N L β ρ m r t n =
      fun σ => ∑ i : Fin N, ∑ p : Box L r, W L r n p * F N L β ρ m r t i p σ := by
  funext σ
  have h (i : Fin N) :
      ∑ p : Box L r, W L r n p * F N L β ρ m r t i p σ =
        (∑ x, smooth n (fun y => (σ y).val i) x ^ 2) -
          2 * (if i = 0 then magnetic N L β ρ m r t else 0) * total i σ +
          volume L r * (if i = 0 then magnetic N L β ρ m r t else 0) ^ 2 := by
    exact (smooth_square n (centered N L β ρ m r t i σ)).symm.trans
      (centered_square hn (fun y => (σ y).val i) _)
  simp only [h, sum_add_distrib, sum_sub_distrib, ite_pow, zero_pow (by decide : 2 ≠ 0),
    mul_ite, ite_mul, mul_zero, zero_mul, sum_ite_eq', mem_univ, ite_true]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Multiplier
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip.Upgrade
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Extend a price from panels of controlled size to every bounded
input. The final exponent in the radius does not depend on the two
moving laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip

open Finset Reference
open Reverse (Cost Test Row lift)
open scoped Classical

variable {a b l L R j M n s k : ℕ} {T τ c y B D : ℝ}

theorem radius_price (h : Window a L R j T τ c y M) (n : ℕ) :
    (1+((M+L*n:ℕ):ℝ))^a ≤ y⁻¹*(1+n)^a := by
  have he : 1+((M+L*n:ℕ):ℝ) ≤ (1+(M:ℝ)+L)*(1+n) := by
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) L,Nat.cast_nonneg (α := ℝ) n,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (Nat.cast_nonneg n)]
  refine (pow_le_pow_left₀ (by positivity) he a).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right h.price (by positivity)

theorem wide_price (hy : 0 < y) (hy' : y ≤ 1) (hb : (j:ℝ) ≤ τ*b)
    (hl : y^(-τ) ≤ 2*(L:ℝ)*n) :
    1 ≤ ((2*(L:ℝ))^b*y^j)*(1+n)^b := by
  have he : (y^j)⁻¹ ≤ (y^(-τ))^b := by
    rw [← Real.rpow_mul_natCast hy.le,← Real.rpow_natCast,← Real.rpow_neg hy.le]
    exact Real.rpow_le_rpow_of_exponent_ge hy hy' (by linarith only [hb])
  have ht := he.trans (pow_le_pow_left₀ (by positivity) (hl.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left zero_le_one) (by positivity))) b)
  rw [mul_pow] at ht
  simpa only [mul_comm,mul_left_comm,mul_assoc] using (inv_le_iff_one_le_mul₀ (by positivity : 0 < y^j)).mp ht

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {F : Row A s}

theorem reserve (h : Window a L R (j+1) T τ c y M) (hy : 0 < y) (hy' : y ≤ 1)
    (hb : (j:ℝ) ≤ τ*b) (hB : 0 ≤ B) (hD : 0 ≤ D) (hf : Cost p k l B F)
    (he : ∀ n (hn : n ≤ s), ((M+L*n:ℕ):ℝ) ≤ y^(-τ) →
      ∀ f : Test A n, (∀ x, |f x| ≤ 1) →
      |F (lift hn f)| ≤ D*y^(j+1)*(1+((M+L*n:ℕ):ℝ))^a) :
    Small F (max a (b+l)) ((D+B*(2*(L:ℝ))^b)*y^j) := by
  intro n hn f hx
  have hi : 1 ≤ 1+(n:ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  rcases le_total ((M+L*n:ℕ):ℝ) (y^(-τ)) with ht|ht
  · refine (he n hn ht f hx).trans ((mul_le_mul_of_nonneg_left
      (radius_price h n) (by positivity)).trans ?_)
    have hh : D*y^(j+1)*(y⁻¹*(1+n)^a) = D*y^j*(1+n)^a := by
      rw [pow_succ,← mul_assoc D,← mul_assoc,mul_assoc (D*y^j),mul_inv_cancel₀ hy.ne',mul_one]
    rw [hh]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (by positivity)) (pow_le_pow_right₀ hi (le_max_left _ _)) (by positivity) (by positivity)
  have hl : y^(-τ) ≤ 2*(L:ℝ)*n := by
    push_cast at ht
    linarith only [ht,h.upper]
  have hu : B ≤ B*(2*(L:ℝ))^b*y^j*(1+n)^b := by
    simpa only [mul_one,← mul_assoc] using mul_le_mul_of_nonneg_left (wide_price hy hy' hb hl) hB
  exact (wide hB hf hn f hx b hu).trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD) (by positivity))
      (pow_le_pow_right₀ hi (le_max_right _ _)) (by positivity) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip
end

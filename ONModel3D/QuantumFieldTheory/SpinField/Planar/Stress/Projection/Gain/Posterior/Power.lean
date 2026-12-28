module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One large summand and the mixed terms

The coefficient of each diagonal twelfth power is one. Every other
term can be paid for by moments of order at most eleven on two
distinct subcubes.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Posterior

theorem power_tangent {x y : ℝ} (hy : 0 ≤ y) (hx : y ≤ x) (k : ℕ) :
    x^(k+1) ≤ y^(k+1) + (k+1:ℝ) * x^k * (x-y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₁ := mul_le_mul_of_nonneg_left ih (hy.trans hx)
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy hx (k+1)) (sub_nonneg.mpr hx)
    rw [Nat.cast_succ]
    simp only [pow_succ] at h₁ h₂ ⊢
    linarith only [h₁, h₂]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def crossTerm (f : ι → ℝ) (i j : ι) := if i = j then 0 else |f i|^11 * |f j|

omit [Fintype ι] in
theorem crossTerm_nonneg (f : ι → ℝ) (i j : ι) : 0 ≤ crossTerm f i j := by
  unfold crossTerm
  split <;> positivity

theorem twelfth [Nonempty ι] (f : ι → ℝ) :
    |∑ i, f i|^12 ≤ ∑ i, |f i|^12 +
      12 * (Fintype.card ι : ℝ)^11 * ∑ i, ∑ j, crossTerm f i j := by
  let S := ∑ i, |f i|
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image Finset.univ (fun j => |f j|) Finset.univ_nonempty
  have h₁ : |f i| ≤ S := Finset.single_le_sum (f := fun j => |f j|) (fun _ _ => abs_nonneg _) hi
  have h₂ : S ≤ Fintype.card ι * |f i| := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using Finset.sum_le_sum hmax
  have h₃ : ∑ j, crossTerm f i j = |f i|^11 * (S - |f i|) := by
    have he (j) : crossTerm f i j = |f i|^11 * |f j| -
        (if i = j then |f i|^11 * |f i| else 0) := by
      by_cases h : i = j <;> simp [crossTerm, h]
    simp only [he, S, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, hi, ite_true]
    ring

  have h₄ : ∑ j, crossTerm f i j ≤ ∑ k, ∑ j, crossTerm f k j :=
    Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun j _ => crossTerm_nonneg f k j)) hi
  have h₅ : |f i|^12 ≤ ∑ j, |f j|^12 :=
    Finset.single_le_sum (f := fun j => |f j|^12) (fun _ _ => by positivity) hi
  have h₆ : S^11 ≤ (Fintype.card ι:ℝ)^11 * |f i|^11 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ ((abs_nonneg _).trans h₁) h₂ _
  refine (pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) 12).trans ?_
  have h₇ := power_tangent (abs_nonneg _) h₁ 11
  norm_num at h₇
  refine h₇.trans (add_le_add h₅ ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₄ (by positivity))
  rw [h₃]
  linarith only [mul_le_mul_of_nonneg_right h₆ (sub_nonneg.mpr h₁)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Posterior
end

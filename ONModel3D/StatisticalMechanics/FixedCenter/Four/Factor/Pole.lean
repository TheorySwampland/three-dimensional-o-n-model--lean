module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Pole.Line
import Mathlib.Tactic.Positivity

/-! Positive residues for the first two rows of `center/factor.md`.
For the second harmonic only, one can read the two rows successively
using the partial fractions of a single directional derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Factor

open Polynomial
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang
open Pole (Resolves blade first blade_read split_blade)

variable {p q : ℝ[X]}

private theorem reciprocal (f : ℕ → ℝ) :
    powerSum f 1 = f 1^2 - 2*f 2 := by
  norm_num [powerSum_eq f 1, powerSum_eq f 0]
  ring

private theorem root_sq (hs : p.Splits) (h₀ : p.eval 0 = 1) {a : ℝ} (ha : p.IsRoot a) :
    a⁻¹ ^ 2 ≤ powerSum p.coeff 1 := by
  obtain ⟨r,hr,he,_⟩ := split_blade h₀ ha
  have hp : p ≠ 0 := fun h => by simp [h] at h₀
  have hs' : r.Splits := hs.of_dvd hp ⟨1 - C a⁻¹ * X, he.trans (by ring)⟩
  have hn : 0 ≤ powerSum r.coeff 1 :=
    powerSum_nonneg (c := r.coeff) (subset_closure ⟨r,hs',hr,rfl⟩) 0
  refine le_trans (le_add_of_nonneg_right hn : a⁻¹^2 ≤ _) ?_
  rw [he, reciprocal, reciprocal]
  norm_num [Pole.coeff_sub, coeff_zero_eq_eval_zero, hr]
  exact le_of_eq (by ring)

/-- The second coefficient of the negative logarithmic derivative in the
second direction, with the first direction as the series variable. -/
def second (p q : ℕ → ℝ) :=
  -q 2 + p 1 * q 1 + (p 2 - p 1^2) * q 0

private theorem blade_second (h₀ : p.eval 0 = 1) {a : ℝ} (ha : p.IsRoot a) :
    second p.coeff (blade p a).coeff = a⁻¹ ^ 3 := by
  obtain ⟨u,hu,he,hb⟩ := split_blade h₀ ha
  rw [hb,he]
  norm_num [second, Pole.coeff_sub, coeff_C_mul, coeff_zero_eq_eval_zero, hu]
  ring

theorem second_le (h : Resolves p q) (hs : p.Splits) (h₀ : p.eval 0 = 1) :
    |second p.coeff q.coeff| ≤ √(p.coeff 1^2 - 2*p.coeff 2) * first p.coeff q.coeff := by
  obtain ⟨d,hd,rfl⟩ := h
  let S := p.roots.toFinset
  have h₁ : first p.coeff (∑ a ∈ S, C (d a) * blade p a).coeff =
      ∑ a ∈ S, d a * first p.coeff (blade p a).coeff := by
    simp only [first,finsetSum_coeff,coeff_C_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h₂ : second p.coeff (∑ a ∈ S, C (d a) * blade p a).coeff =
      ∑ a ∈ S, d a * second p.coeff (blade p a).coeff := by
    simp only [second,finsetSum_coeff,coeff_C_mul,Finset.mul_sum,← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [← reciprocal, h₁, h₂, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => ?_)
  have hz := isRoot_of_mem_roots (Multiset.mem_toFinset.mp ha)
  have hp : |a⁻¹| ≤ √(powerSum p.coeff 1) :=
    (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt (root_sq hs h₀ hz))
  rw [blade_second h₀ hz, (blade_read h₀ hz).1, abs_mul, abs_of_nonneg (hd a ha),
    abs_pow, pow_succ, sq_abs, mul_left_comm _ (d a), mul_comm (a⁻¹ ^ 2)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (sq_nonneg _)) (hd a ha)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Factor
end

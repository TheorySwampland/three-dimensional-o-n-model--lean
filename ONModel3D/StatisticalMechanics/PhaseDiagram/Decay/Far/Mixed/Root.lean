module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Root
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A quartic polynomial with real roots is determined by its first three coefficients, if they
are those of `(1 + t) ^ 4`. The defect of the first three coefficients is the sum of the squares
of the differences of the inverse roots from `-1`, replica/reserve.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed

open Polynomial
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang (factorization)

/-- The polynomial of five coefficients. -/
def quartic (a : ℕ → ℝ) : ℝ[X] := ∑ k ∈ Finset.range 5, C (a k) * X ^ k

theorem quartic_coeff (a : ℕ → ℝ) {k : ℕ} (hk : k < 5) : (quartic a).coeff k = a k := by
  simp only [quartic, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr hk)]

theorem quartic_degree (a : ℕ → ℝ) : (quartic a).natDegree ≤ 4 :=
  natDegree_sum_le_of_forall_le _ _ fun k hk =>
    (natDegree_C_mul_X_pow_le _ _).trans (by have := Finset.mem_range.mp hk; omega)

/-- The defect of the first three coefficients. -/
def lack (a : ℕ → ℝ) : ℝ := a 1 ^ 2 - 2 * a 0 * a 1 + 4 * a 0 ^ 2 - 2 * a 0 * a 2

/-- The first coefficients of a product of linear factors. -/
theorem prod_coeff {ι : Type*} [DecidableEq ι] (T : Finset ι) (r : ι → ℝ) :
    (∏ i ∈ T, (1 - C (r i) * X) : ℝ[X]).coeff 0 = 1 ∧
      (∏ i ∈ T, (1 - C (r i) * X) : ℝ[X]).coeff 1 = -∑ i ∈ T, r i ∧
        2 * (∏ i ∈ T, (1 - C (r i) * X) : ℝ[X]).coeff 2 = (∑ i ∈ T, r i) ^ 2 - ∑ i ∈ T, r i ^ 2 := by
  induction T using Finset.induction_on with
  | empty => simp [coeff_one]
  | insert i T hi ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    set q := ∏ i ∈ T, (1 - C (r i) * X)
    have e (n : ℕ) : ((1 - C (r i) * X) * q).coeff (n + 1) = q.coeff (n + 1) - r i * q.coeff n := by
      rw [sub_mul, one_mul, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_mul]
    refine ⟨?_, ?_, ?_⟩
    · rw [mul_coeff_zero, h0]; simp
    · rw [e 0, h0, h1]; ring
    · rw [e 1, h1, mul_sub, h2]; ring

theorem pow_card_le {ι : Type*} [DecidableEq ι] {c : ℝ} (hc : 0 ≤ c) (T : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ T, c ≤ f i) : c ^ T.card ≤ ∏ i ∈ T, f i := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
    exact mul_le_mul (h i (Finset.mem_insert_self i T))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk)) (pow_nonneg hc _)
      (hc.trans (h i (Finset.mem_insert_self i T)))

theorem rigid {a : ℕ → ℝ} (hs : (quartic a).Splits) (h0 : 0 ≤ a 0) (h4 : 0 ≤ a 4) :
    0 ≤ lack a ∧ a 0 - 4 * √(lack a) ≤ a 4 := by
  classical
  rcases h0.eq_or_lt with h0 | h0
  · refine ⟨by rw [lack, ← h0]; nlinarith [sq_nonneg (a 1)], ?_⟩
    rw [← h0]
    linarith [Real.sqrt_nonneg (lack a)]
  -- the normalized polynomial and its factors
  let p : ℝ[X] := C (a 0)⁻¹ * quartic a
  have hp : p.Splits := (Splits.C _).mul hs
  have hc {k : ℕ} (hk : k < 5) : p.coeff k = a k / a 0 := by
    rw [coeff_C_mul, quartic_coeff a hk, inv_mul_eq_div]
  have hp0 : p.eval 0 = 1 := by
    rw [← coeff_zero_eq_eval_zero, hc (by norm_num), div_self h0.ne']
  obtain ⟨n, r, hr⟩ := factorization hp hp0
  let T := Finset.univ.filter fun i => r i ≠ 0
  have hT : p = ∏ i ∈ T, (1 - C (r i) * X) := by
    rw [hr]
    refine (Finset.prod_subset (Finset.filter_subset _ _) fun i _ hi => ?_).symm
    have : r i = 0 := by simpa [T] using hi
    rw [this]; simp
  have hd (i : Fin n) (hi : i ∈ T) : (1 - C (r i) * X : ℝ[X]).natDegree = 1 ∧
      (1 - C (r i) * X : ℝ[X]).leadingCoeff = -r i := by
    have hi : -r i ≠ 0 := neg_ne_zero.mpr (Finset.mem_filter.mp hi).2
    have e : (1 - C (r i) * X : ℝ[X]) = C (-r i) * X + C 1 := by rw [C_neg, C_1]; ring
    rw [e]
    exact ⟨natDegree_linear hi, leadingCoeff_linear hi⟩
  have hne (i : Fin n) (hi : i ∈ T) : (1 - C (r i) * X : ℝ[X]) ≠ 0 := fun h => by
    have := (hd i hi).1
    rw [h, natDegree_zero] at this
    exact zero_ne_one this
  have hcard : p.natDegree = T.card := by
    rw [hT, natDegree_prod _ _ hne, Finset.sum_congr rfl fun i hi => (hd i hi).1]
    simp
  have hcard4 : T.card ≤ 4 := by
    rw [← hcard]
    exact (natDegree_C_mul_le _ _).trans (quartic_degree a)
  obtain ⟨-, c1, c2⟩ := prod_coeff T r
  rw [← hT, hc (by norm_num)] at c1 c2
  -- the defect as a sum of squares
  set s := √(lack a) / a 0 with hsdef
  have hs0 : 0 ≤ s := by positivity
  have hsq : ∑ i ∈ T, (r i + 1) ^ 2 + (4 - T.card) = lack a / a 0 ^ 2 := by
    have e1 : ∑ i ∈ T, (r i + 1) ^ 2 = ∑ i ∈ T, r i ^ 2 + 2 * ∑ i ∈ T, r i + T.card := by
      simp only [add_sq, mul_one, one_pow, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
    have e2 : lack a / a 0 ^ 2 = (a 1 / a 0) ^ 2 - 2 * (a 1 / a 0) + 4 - 2 * (a 2 / a 0) := by
      rw [lack]; field_simp
    rw [e1, e2, c1, c2]; ring
  have hT4 : (T.card : ℝ) ≤ 4 := by exact_mod_cast hcard4
  have hl : 0 ≤ lack a := by
    have : 0 ≤ lack a / a 0 ^ 2 := by
      rw [← hsq]
      have := Finset.sum_nonneg fun i (_ : i ∈ T) => sq_nonneg (r i + 1)
      linarith
    by_contra hn
    exact absurd this (not_le.mpr (div_neg_of_neg_of_pos (not_le.mp hn) (by positivity)))
  refine ⟨hl, ?_⟩
  have hs2 : lack a / a 0 ^ 2 = s ^ 2 := by rw [hsdef, div_pow, Real.sq_sqrt hl]
  have key : 1 - 4 * s ≤ a 4 / a 0 := by
    rcases le_or_gt 1 s with h1 | h1
    · have : 0 ≤ a 4 / a 0 := by positivity
      linarith
    · have hs1 : s ^ 2 < 1 := by nlinarith
      have h5 := Finset.sum_nonneg fun i (_ : i ∈ T) => sq_nonneg (r i + 1)
      have hT3 : (3:ℝ) < T.card := by rw [hs2] at hsq; linarith
      have hTc : T.card = 4 := le_antisymm hcard4 (by exact_mod_cast hT3)
      have hroot (i : Fin n) (hi : i ∈ T) : 1 - s ≤ -r i := by
        have h6 := Finset.single_le_sum (f := fun i => (r i + 1) ^ 2) (fun i _ => sq_nonneg _) hi
        rw [hTc, hs2] at hsq
        have h6' : (r i + 1) ^ 2 ≤ ∑ i ∈ T, (r i + 1) ^ 2 := h6
        have h7 := abs_le_of_sq_le_sq' (by push_cast at hsq; linarith : (r i + 1) ^ 2 ≤ s ^ 2) hs0
        linarith [h7.1]
      have h8 : a 4 / a 0 = ∏ i ∈ T, -r i := by
        rw [← hc (by norm_num), ← hTc, ← hcard]
        change p.leadingCoeff = _
        rw [hT, leadingCoeff_prod]
        exact Finset.prod_congr rfl fun i hi => (hd i hi).2
      have h9 : (1 - s) ^ T.card ≤ ∏ i ∈ T, -r i := by
        exact pow_card_le (by linarith) T _ hroot
      have h10 := one_add_mul_le_pow (a := -s) (by linarith) 4
      rw [hTc] at h9
      rw [h8]
      push_cast at h10
      rw [← sub_eq_add_neg] at h10
      linarith
  have e : √(lack a) = s * a 0 := by rw [hsdef]; field_simp
  rw [e]
  have := (le_div_iff₀ h0).mp key
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed
end

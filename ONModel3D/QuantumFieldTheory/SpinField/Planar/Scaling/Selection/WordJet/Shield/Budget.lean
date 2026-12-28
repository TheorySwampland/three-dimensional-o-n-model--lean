module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine.Moment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fixed-order growth of products of local weights. The number of
weights may itself be exponential in the depth. After a single
dilation their total cost is polynomial in that number. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield

open Finset PowerSeries Real

variable {Ω A : Type} {s : Finset Ω} {q : Ω → ℝ} {k p : ℕ} {K : ℝ} {T : Finset A}
    {F : A → Ω → Direction}

/-- Terms of total degree k can use at most k nonconstant factors. -/
theorem product_cost {f : A → Direction}
    (h : ∀ i ∈ T, constantCoeff (f i) = 1) (k : ℕ) :
    testNorm k 1 (∏ i ∈ T, f i) ≤
      (1 + ∑ i ∈ T, testNorm k 1 (f i)) ^ k * exp 1 := by
  let M := 1 + ∑ i ∈ T, testNorm k 1 (f i)
  have hM : 1 ≤ M := le_add_of_nonneg_right (sum_nonneg fun _ _ => apply_nonneg _ _)
  have h₀ := zero_lt_one.trans_le hM
  have hr := inv_pos.mpr h₀
  have hu := (inv_le_one₀ h₀).mpr hM
  have he (i) (hi : i ∈ T) :
      testNorm k M⁻¹ (f i) ≤ 1 + M⁻¹ * testNorm k 1 (f i) := by
    have hv := test_positive hr.le hu k (f i)
    rw [coeff_zero_eq_constantCoeff_apply, h i hi, map_one] at hv
    exact (sub_add_bound _ _ 1).trans ((add_le_add hv (test_one _ _).le).trans_eq (add_comm _ _))
  have hp := prod_le (test_one k M⁻¹).le T f he
  have hh := hp.trans (prod_one_add_le_exp_sum T (fun i =>
    mul_nonneg hr.le (apply_nonneg (testNorm k 1) (f i))))
  rw [← mul_sum] at hh
  have hm : M⁻¹ * (∑ i ∈ T, testNorm k 1 (f i)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hr.le).trans_eq
      (inv_mul_cancel₀ h₀.ne')
  have hp' := Refine.recover_radius hr hu k (∏ i ∈ T, f i)
  rw [inv_inv] at hp'
  exact hp'.trans (mul_le_mul_of_nonneg_left (hh.trans (exp_le_exp.mpr hm))
    (pow_nonneg h₀.le _))

/-- One moment of order k*p per local factor controls the p-th moment
of every retained subproduct. -/
theorem product_moment (hq : ∀ x ∈ s, 0 ≤ q x)
    (hm : ∑ x ∈ s, q x ≤ K)
    (h : ∀ i ∈ T, ∀ x ∈ s, constantCoeff (F i x) = 1)
    (he : ∀ i ∈ T, ∑ x ∈ s, q x * testNorm k 1 (F i x)^(k*p) ≤ K) :
    ∑ x ∈ s, q x * testNorm k 1 (∏ i ∈ T, F i x)^p ≤
      ((T.card+1:ℝ)^(k*p+1) * K) * (exp 1)^p := by
  let Z (x : Ω) (i : Option A) := i.elim 1 fun j => testNorm k 1 (F j x)
  have hz (x : Ω) (i : Option A) : 0 ≤ Z x i := by
    cases i with
    | none => exact zero_le_one
    | some _ => exact apply_nonneg _ _
  have hl : ∀ i ∈ T.insertNone, ∑ x ∈ s, q x * Z x i^(k*p) ≤ K := by
    rw [forall_mem_insertNone]
    exact ⟨by simpa [Z] using hm, he⟩
  have hc := sum_moment hq insertNone_nonempty Z (fun x _ i _ => hz x i) hl
  rw [card_insertNone, Nat.cast_add, Nat.cast_one] at hc
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun x hx => ?_
  rw [sum_insertNone, mul_assoc, pow_mul, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (apply_nonneg _ _)
    (product_cost (f := fun i => F i x) (fun i hi => h i hi x hx) k) p) (hq x hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield

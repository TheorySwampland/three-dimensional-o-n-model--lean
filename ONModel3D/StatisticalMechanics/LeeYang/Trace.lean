module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Directional derivatives and the trace bound in continuity/cone-heat.md,
lines 60–70. Each root contributes a factor with constant coefficient one.
Unused slots have zero slope, including for constant polynomials. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Polynomial

variable {k : ℕ} {p : ℝ[X]}

theorem curvature_le (hk : 0 < k) (lam : Fin k → ℝ) :
    (∑ r, lam r)^2 - ∑ r, (lam r)^2 ≤ ((k:ℝ) - 1) / k * (∑ r, lam r)^2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := lam)
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.mpr hk)]
  linarith only [h]

theorem trace_le {E : Type*} [Fintype E] (hk : 2 ≤ k) (l q : E → ℝ)
    (hl : ∀ w : E → ℝ, (∑ i, (w i)^2) ≤ 1 → |∑ i, w i * l i| ≤ (k:ℝ))
    (hq : ∀ i, q i ≤ ((k:ℝ)-1) / k * (l i)^2) :
    ∑ i, q i ≤ (k:ℝ) * ((k:ℝ) - 1) := by
  have hk' : (1:ℝ) ≤ k := Nat.one_le_cast.mpr (by omega)
  have hp : (0:ℝ) < k := zero_lt_one.trans_le hk'
  have hb : (∑ i, (l i)^2) ≤ (k:ℝ)^2 := by
    rcases le_or_gt (∑ i, (l i)^2) 0 with hn | hn
    · exact hn.trans (sq_nonneg _)
    let d := Real.sqrt (∑ i, (l i)^2)
    have hd : 0 < d := Real.sqrt_pos.mpr hn
    have hs : (∑ i, (l i)^2) = d^2 := (Real.sq_sqrt hn.le).symm
    have hw : (∑ i, (l i / d)^2) ≤ 1 := by
      simp only [div_pow, ← Finset.sum_div, hs, div_self (sq_pos_of_pos hd).ne', le_refl]
    have hc := (le_abs_self _).trans (hl (fun i => l i / d) hw)
    simp only [div_mul_eq_mul_div, ← sq, ← Finset.sum_div, hs] at hc
    rw [sq, mul_div_cancel_right₀ _ hd.ne'] at hc
    exact hs.trans_le (pow_le_pow_left₀ hd.le hc _)
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => hq i).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hb
    (div_nonneg (sub_nonneg.mpr hk') hp.le)).trans_eq ?_
  rw [sq, ← mul_assoc, div_mul_cancel₀ _ hp.ne', mul_comm]

private theorem constant_eq_one (hd : p.natDegree = 0) (h0 : p.eval 0 = 1) : p = 1 := by
  rw [eq_C_of_natDegree_eq_zero hd, coeff_zero_eq_eval_zero, h0, map_one]

theorem exists_linear_factors (hs : p.Splits) (hd : p.natDegree ≤ k) (h0 : p.eval 0 = 1)
    (hn : ∀ t ∈ Set.Icc (-1:ℝ) 1, p.eval t ≠ 0) :
    ∃ lam : Fin k → ℝ, (∀ i, |lam i| ≤ 1) ∧ p = ∏ i, (1 + C (lam i) * X) := by
  induction k generalizing p with
  | zero =>
    exact ⟨0, by simp, by simp [constant_eq_one (Nat.eq_zero_of_le_zero hd) h0]⟩
  | succ k ih =>
    by_cases hc : p.natDegree = 0
    · exact ⟨0, by simp, by simp [constant_eq_one hc h0]⟩
    obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero (hs.roots_ne_zero hc)
    have hroot := isRoot_of_mem_roots hr
    have habs : 1 < |r| := lt_of_not_ge fun h => hn r (abs_le.mp h) hroot
    have hr0 : -r ≠ 0 := neg_ne_zero.mpr (abs_pos.mp (zero_lt_one.trans habs))
    obtain ⟨q,he⟩ := dvd_iff_isRoot.mpr hroot
    have hp : p ≠ 0 := fun h => by simp [h] at h0
    have hq : q ≠ 0 := fun h => hp (by rw [he, h, mul_zero])
    let a := (-r)⁻¹
    let Q := C (-r) * q
    have hfac : p = (1 + C a * X) * Q := by
      have hm : (1 + C a * X) * C (-r) = X - C r := by
        rw [add_mul, one_mul, mul_right_comm, ← map_mul, inv_mul_cancel₀ hr0, map_one,
          one_mul, map_neg, add_comm, sub_eq_add_neg]
      rw [he, ← hm, mul_assoc]
    have hs' : Q.Splits := hs.of_dvd hp ⟨_, hfac.trans (mul_comm _ _)⟩
    have hd' : Q.natDegree ≤ k := by
      rw [he, natDegree_mul (X_sub_C_ne_zero _) hq, natDegree_X_sub_C] at hd
      unfold Q
      rw [natDegree_C_mul hr0]
      omega
    have h0' : Q.eval 0 = 1 := by simpa only [hfac, eval_mul, eval_add, eval_one, eval_X,
      mul_zero, add_zero, one_mul] using h0
    have hn' (t) (ht : t ∈ Set.Icc (-1:ℝ) 1) : Q.eval t ≠ 0 :=
      fun h => hn t ht (by rw [hfac, eval_mul, h, mul_zero])
    obtain ⟨lam, hb, hl⟩ := ih hs' hd' h0' hn'
    refine ⟨Fin.cons a lam, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [Fin.cons_zero, show a = (-r)⁻¹ from rfl, abs_inv, abs_neg]
        exact inv_le_one_of_one_le₀ habs.le
      · rw [Fin.cons_succ]
        exact hb j
    · simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ← hl, hfac]

private theorem factor_derivatives (lam : Fin k → ℝ) :
    let Q : ℝ[X] := ∏ i, (1 + C (lam i) * X)
    Q.eval 0 = 1 ∧ Q.derivative.eval 0 = ∑ i, lam i ∧
      Q.derivative.derivative.eval 0 = (∑ i, lam i)^2 - ∑ i, (lam i)^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h0,h1,h2⟩ := ih (fun i => lam i.succ)
    simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, derivative_mul, derivative_add,
      derivative_one, derivative_X, derivative_zero, derivative_C, eval_mul, eval_add, eval_C, eval_X,
      eval_one, eval_zero, h0, h1, h2]
    constructor
    · ring
    constructor <;> ring

theorem exists_slopes (hs : p.Splits) (hd : p.natDegree ≤ k) (h0 : p.eval 0 = 1)
    (hn : ∀ t ∈ Set.Icc (-1:ℝ) 1, p.eval t ≠ 0) :
    ∃ lam : Fin k → ℝ, (∀ i, |lam i| ≤ 1) ∧ p.derivative.eval 0 = ∑ i, lam i ∧
      p.derivative.derivative.eval 0 = (∑ i, lam i)^2 - ∑ i, (lam i)^2 := by
  obtain ⟨lam, hb, rfl⟩ := exists_linear_factors hs hd h0 hn
  exact ⟨lam, hb, (factor_derivatives lam).2⟩

theorem derivative_bounds (hk : 0 < k) (hs : p.Splits) (hd : p.natDegree ≤ k)
    (h0 : p.eval 0 = 1) (hn : ∀ t ∈ Set.Icc (-1:ℝ) 1, p.eval t ≠ 0) :
    |p.derivative.eval 0| ≤ (k:ℝ) ∧
      p.derivative.derivative.eval 0 ≤ ((k:ℝ)-1) / k * (p.derivative.eval 0)^2 := by
  obtain ⟨lam,hb,h1,h2⟩ := exists_slopes hs hd h0 hn
  rw [h1,h2]
  refine ⟨(Finset.abs_sum_le_sum_abs _ _).trans ?_, curvature_le hk lam⟩
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end

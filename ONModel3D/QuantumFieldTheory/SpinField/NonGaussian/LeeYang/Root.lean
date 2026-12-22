module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Series
public import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring

/-!
# Reciprocal roots with multiplicity

On a real-rooted polynomial normalized at zero the negative logarithmic
derivative records the power sums of the reciprocal roots. We use the
polynomial identity before passing to any limit in os/gaussian.md (1).
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang

open Polynomial

private theorem factorization {p : ℝ[X]} (hs : p.Splits) (h0 : p.eval 0 = 1) :
    ∃ (k : ℕ) (r : Fin k → ℝ), p = ∏ i, (1 - C (r i) * X) := by
  let L := p.roots.toList
  have he : (List.ofFn L.get : Multiset ℝ) = p.roots := by
    rw [List.ofFn_get, Multiset.coe_toList]
  have hprod (x : ℝ) : p.eval x = p.leadingCoeff * ∏ i, (x - L.get i) := by
    rw [hs.eval_eq_prod_roots, ← he, Multiset.map_coe, Multiset.prod_coe,
      List.map_ofFn, Fin.prod_ofFn]
    rfl
  have hn (i : Fin L.length) : L.get i ≠ 0 := by
    have hm : L.get i ∈ p.roots := Multiset.mem_toList.mp (List.get_mem L i)
    intro hi
    have hz := isRoot_of_mem_roots hm
    rw [IsRoot.def, hi, h0] at hz
    exact one_ne_zero hz
  refine ⟨L.length, fun i => (L.get i)⁻¹, Polynomial.funext fun x => ?_⟩
  rw [eval_prod, hprod x]
  conv_rhs => rw [← one_mul (∏ _ : Fin L.length, _), ← h0, hprod 0, mul_assoc,
    ← Finset.prod_mul_distrib]
  refine congrArg (p.leadingCoeff * ·) (Finset.prod_congr rfl fun i _ => ?_)
  rw [eval_sub, eval_one, eval_mul, eval_C, eval_X, zero_sub, neg_mul, mul_sub, mul_one,
    ← mul_assoc, mul_inv_cancel₀ (hn i), one_mul, neg_sub]

private theorem geometric_coeff (r : ℝ) (q : ℝ[X]) (n : ℕ) :
    ∑ j ∈ Finset.range (n+1), r^(j+1) * ((1-C r*X)*q).coeff (n-j) =
      r * q.coeff n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have he : (∑ j ∈ Finset.range (n+1),
        r^(j+1+1) * ((1-C r*X)*q).coeff (n+1-(j+1))) = r * (r * q.coeff n) := by
      conv_rhs => rw [← ih, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [pow_succ', mul_assoc, Nat.add_sub_add_right]
    rw [he, Nat.sub_zero, pow_one, sub_mul, one_mul, mul_right_comm (C r) X,
      coeff_sub, coeff_mul_X, coeff_C_mul]
    ring

private theorem derivative_coeff {k : ℕ} (r : Fin k → ℝ) (n : ℕ) :
    let p : ℝ[X] := ∏ i, (1 - C (r i) * X);
    -(p.coeff (n+1) * ((n : ℝ)+1)) =
      ∑ j ∈ Finset.range (n+1), (∑ i, (r i)^(j+1)) * p.coeff (n-j) := by
  intro p
  rw [← coeff_derivative]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold p
  rw [derivative_prod_finset, finsetSum_coeff, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [derivative_sub, derivative_one, derivative_C_mul, derivative_X, mul_one,
    zero_sub, mul_neg, coeff_neg, coeff_mul_C, neg_neg]
  rw [mul_comm]
  refine (geometric_coeff (r i) (∏ j ∈ Finset.univ.erase i, (1-C (r j)*X)) n).symm.trans ?_
  rw [Finset.mul_prod_erase _ (fun j => (1-C (r j)*X)) hi]

/-- The same finite list of real reciprocal roots works at every order. -/
theorem powerSum_of_splits {p : ℝ[X]} (hs : p.Splits) (h0 : p.eval 0 = 1) :
    ∃ (k : ℕ) (r : Fin k → ℝ), ∀ n : ℕ, powerSum p.coeff n = ∑ i, (r i)^(n+1) := by
  obtain ⟨k,r,hr⟩ := factorization hs h0
  refine ⟨k,r,fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hd := derivative_coeff r n
    dsimp at hd
    rw [← hr, Finset.sum_range_succ, Nat.sub_self, coeff_zero_eq_eval_zero, h0, mul_one] at hd
    rw [powerSum_eq, hd, add_comm, add_sub_assoc]
    have he : (∑ j ∈ Finset.range n, (∑ i, r i^(j+1)) * p.coeff (n-j)) =
        ∑ j ∈ Finset.range n, powerSum p.coeff j * p.coeff (n-j) :=
      Finset.sum_congr rfl fun j hj => by rw [ih j (Finset.mem_range.mp hj)]
    rw [he, sub_self, add_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang
end

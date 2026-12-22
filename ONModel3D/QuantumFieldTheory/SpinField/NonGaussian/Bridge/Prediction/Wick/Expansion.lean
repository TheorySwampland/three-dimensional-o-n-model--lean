module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick.Gram

/-! Coefficient extraction for a homogeneous deletion operator.
At a fixed pair of label sets only one exponential coefficient survives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick

open Filter NormedSpace
open scoped Topology
open scoped ComplexConjugate
variable {I : Type} [DecidableEq I] [Fintype I]

omit [DecidableEq I] in
theorem exp_series (A : Operator I) (x : Pair I) :
    HasSum (fun n : ℕ => (n.factorial:ℂ)⁻¹ • ((A^n) x)) (exp A x) := by
  have h := expSeries_hasSum_exp (𝕂 := ℂ) A
  rw [expSeries_apply_eq'] at h
  simpa only [ContinuousLinearMap.apply_apply,smul_apply] using
    (ContinuousLinearMap.apply ℂ (Pair I) x).hasSum h

omit [DecidableEq I] in
theorem exp_entry (A : Operator I) (x : Pair I) (p : Finset I × Finset I) :
    HasSum (fun n : ℕ => (n.factorial:ℂ)⁻¹ * ((A^n) x p)) (exp A x p) := by
  let ev : Pair I →L[ℂ] ℂ := ContinuousLinearMap.proj p
  exact ev.hasSum (exp_series A x)

omit [DecidableEq I] in
theorem exp_levels (A : Operator I) (x F : Pair I) (sz : Finset I × Finset I → ℕ)
    (h₀ : ∀ p, x p = if sz p = 0 then F p else 0)
    (h₁ : ∀ n : ℕ, ∀ p,
      A (fun q => if sz q = n then F q else 0) p =
        if sz p = n+1 then (↑(n+1:ℕ):ℂ) * F p else 0) :
    exp A x = F := by
  have he (n : ℕ) : (A^n) x = (n.factorial:ℂ) • (fun p => if sz p = n then F p else 0) := by
    induction n with
    | zero =>
      rw [pow_zero,one_apply_eq_self,Nat.factorial_zero,Nat.cast_one,one_smul]
      exact funext h₀
    | succ n ih =>
      rw [pow_succ',mul_apply_eq_comp,ih,map_smul,Nat.factorial_succ,Nat.cast_mul]
      funext p
      simp only [Pi.smul_apply,smul_eq_mul,h₁]
      split <;> ring
  funext p
  refine (exp_entry A x p).unique ?_
  refine (hasSum_ite_eq' (sz p) (F p)).congr_fun (fun n => ?_)
  rw [he,Pi.smul_apply,smul_eq_mul,inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

theorem kernel_apply (C : I → I → ℂ) (x : Pair I) (S T : Finset I) :
    kernel C x (S,T) =
      ∑ i ∈ S, ∑ j ∈ T, C i j * x (S.erase i,T.erase j) := by
  simp only [kernel,sum_apply,Finset.sum_apply,smul_apply,Pi.smul_apply,smul_eq_mul,
    mul_apply_eq_comp,left_apply,right_apply]
  rw [← Finset.sum_subset (Finset.subset_univ S) (by
    intro i _ hi
    simp [hi])]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [hi,ite_true,mul_ite,mul_zero,← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter]

def field (b : I → ℂ) : Operator I := first (fun i => conj (b i)) + second b

theorem field_apply (b : I → ℂ) (x : Pair I) (S T : Finset I) :
    field b x (S,T) =
      (∑ i ∈ S, conj (b i) * x (S.erase i,T)) + ∑ j ∈ T, b j * x (S,T.erase j) := by
  simp only [field,add_apply,Pi.add_apply,first_apply,second_apply,diff]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick
end

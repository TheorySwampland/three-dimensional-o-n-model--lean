module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Smooth.Node
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current.Extrapolate
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The Newton approximation on a single relative position line and its square
error from the highest forward difference, slow/translate.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct

open Finset fwdDiff Polynomial

variable {D x n : ℕ}

/-- The evaluation of the first n Newton terms. -/
def approx (n : ℕ) (f : ℕ → ℝ) (x : ℕ) :=
  ∑ i ∈ range n, Δ_[1]^[i] f 0 * x.choose i

theorem approx_zero (n : ℕ) (f : ℕ → ℝ) : approx (n+1) f 0 = f 0 := by
  rw [approx,sum_range_succ']
  simp

theorem approx_diff (n : ℕ) (f : ℕ → ℝ) : Δ_[1] (approx (n+1) f) = approx n (Δ_[1] f) := by
  funext x
  rw [fwdDiff,approx,approx,approx,sum_range_succ',sum_range_succ']
  simp only [Nat.choose_zero_right,Nat.cast_one,mul_one,add_sub_add_right_eq_sub]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Function.iterate_succ_apply,Nat.choose_succ_succ,Nat.cast_add]
  ring

/-- One discrete integration, in square norm. -/
theorem square_sum (f : ℕ → ℝ) (h : f 0 = 0) (hx : x ≤ D) :
    f x ^ 2 ≤ (D:ℝ) * ∑ i ∈ range D, (Δ_[1] f i)^2 := by
  have h₁ := sum_mul_sq_le_sq_mul_sq (range x) (fun _ => (1:ℝ)) (Δ_[1] f)
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,fwdDiff,
    sum_range_sub,h,sub_zero] at h₁
  refine h₁.trans (mul_le_mul (Nat.cast_le.mpr hx) ?_ (sum_nonneg fun _ _ => sq_nonneg _)
    (Nat.cast_nonneg D))
  exact sum_le_sum_of_subset_of_nonneg (range_mono hx) fun _ _ _ => sq_nonneg _

theorem error (hn : 1 ≤ n) (f : ℕ → ℝ) (hx : x ≤ D) :
    (f x - approx n f x)^2 ≤ (D:ℝ)^(2*n-1) * ∑ i ∈ range D, (Δ_[1]^[n] f i)^2 := by
  induction n, hn using Nat.le_induction generalizing f x with
  | base =>
    have he : Δ_[1] (fun i => f i - approx 1 f i) = Δ_[1] f := by
      funext i
      simp [fwdDiff,approx]
    have h₁ := square_sum (fun i => f i - approx 1 f i) (by rw [approx_zero,sub_self]) hx
    simpa only [he,Function.iterate_one,show 2*1-1=1 by decide,pow_one] using h₁
  | succ n hn ih =>
    let g i := f i - approx (n+1) f i
    have h₁ := square_sum g (by unfold g; rw [approx_zero,sub_self]) hx
    have h₂ (i) : Δ_[1] g i = Δ_[1] f i - approx n (Δ_[1] f) i := by
      rw [← approx_diff]; simp only [fwdDiff,g]; ring
    refine h₁.trans (le_trans (mul_le_mul_of_nonneg_left
      (sum_le_sum (fun i hi => (congrArg (· ^ 2) (h₂ i)).le.trans
        (ih (Δ_[1] f) (mem_range.mp hi).le))) (Nat.cast_nonneg D)) ?_)
    rw [sum_const,card_range,nsmul_eq_mul,Function.iterate_succ_apply,
      show 2*(n+1)-1 = 1+1+(2*n-1) by omega,pow_add,pow_add,pow_one]
    exact le_of_eq (by ring)

/-- The same approximation evaluated by an ordinary real polynomial. -/
theorem polynomial (hn : 1 ≤ n) (f : ℕ → ℝ) :
    ∃ p : ℝ[X], p.degree < n ∧ ∀ x : ℕ, p.eval (x : ℝ) = approx n f x := by
  let c (i : ℕ) : ℝ[X] := C (Δ_[1]^[i] f 0 * (i.factorial:ℝ)⁻¹) * descPochhammer ℝ i
  refine ⟨∑ i ∈ range n, c i,?_,fun x => ?_⟩
  · refine degree_le_natDegree.trans_lt ?_
    suffices (∑ i ∈ range n, c i).natDegree < n by exact_mod_cast this
    suffices (∑ i ∈ range n, c i).natDegree ≤ n-1 by omega
    refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    exact (natDegree_C_mul_le _ _).trans ((descPochhammer_natDegree _ _).trans_le
      (by have := mem_range.mp hi; omega))
  · rw [eval_finsetSum,approx]
    refine sum_congr rfl fun i _ => ?_
    simp only [c,eval_mul,eval_C,descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
    field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct
end

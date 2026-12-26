module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local.Polynomial
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations

/-! Track coefficients at prescribed degree bounds. No equality of
the degree with its bound is needed, even when products cancel. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local.TopTerm

open Polynomial

variable {F G : ℝ → ℂ} {n m : ℕ} {a b : ℂ}

theorem constant (a : ℂ) : TopTerm (fun _ => a) 0 a :=
  ⟨C a, by simp, coeff_C_zero, fun _ => eval_C⟩

theorem step (h : TopTerm F n a) (g : TopTerm G n b) :
    TopTerm (fun t => F t + (t : ℂ) * G t) (n+1) b := by
  obtain ⟨p,hp,_,ep⟩ := h
  obtain ⟨q,hq,cq,eq⟩ := g
  refine ⟨p + X * q,natDegree_add_le_of_degree_le (hp.trans (Nat.le_succ _)) ?_,?_,?_⟩
  · exact natDegree_mul_le.trans (by rw [natDegree_X,Nat.add_comm]; omega)
  · rw [coeff_add, coeff_eq_zero_of_natDegree_lt (hp.trans_lt (Nat.lt_succ_self n)),
      coeff_X_mul,cq,zero_add]
  · intro t
    rw [eval_add,eval_mul,eval_X,ep,eq]

theorem mul (h : TopTerm F n a) (g : TopTerm G m b) :
    TopTerm (fun t => F t * G t) (n+m) (a*b) := by
  obtain ⟨p,hp,cp,ep⟩ := h
  obtain ⟨q,hq,cq,eq⟩ := g
  refine ⟨p * q,natDegree_mul_le_of_le hp hq,?_,fun t => ?_⟩
  · rw [coeff_mul_add_eq_of_natDegree_le hp hq,cp,cq]
  · rw [eval_mul,ep,eq]

theorem div_const (h : TopTerm F n a) (c : ℂ) : TopTerm (fun t => F t / c) n (a / c) := by
  simpa only [Nat.add_zero,div_eq_mul_inv] using h.mul (constant c⁻¹)

theorem sub (h : TopTerm F n a) (g : TopTerm G n b) :
    TopTerm (fun t => F t - G t) n (a-b) := by
  obtain ⟨p,hp,cp,ep⟩ := h
  obtain ⟨q,hq,cq,eq⟩ := g
  refine ⟨p - q,(natDegree_sub_le _ _).trans (max_le hp hq),?_,fun t => ?_⟩
  · rw [coeff_sub,cp,cq]
  · rw [eval_sub,ep,eq]

theorem sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℂ} {c : ι → ℂ}
    (h : ∀ i ∈ s, TopTerm (f i) n (c i)) :
    TopTerm (fun t => ∑ i ∈ s, f i t) n (∑ i ∈ s, c i) := by
  unfold TopTerm at h
  choose! p hp cp ep using h
  refine ⟨∑ i ∈ s, p i,natDegree_sum_le_of_forall_le _ _ hp,?_,fun t => ?_⟩
  · rw [finsetSum_coeff]
    exact Finset.sum_congr rfl cp
  · rw [eval_finsetSum]
    exact Finset.sum_congr rfl fun i hi => ep i hi t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local.TopTerm

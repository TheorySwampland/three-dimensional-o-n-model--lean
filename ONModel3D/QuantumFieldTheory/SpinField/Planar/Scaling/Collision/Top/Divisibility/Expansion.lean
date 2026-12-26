module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Power.Step
import Mathlib.Data.Nat.Choose.Sum

/-! Expand a symmetric power after shifting one labelled coefficient.
The exponent of the shift counts exactly the repeated copies of that
label. No distinctness is required of the list of positions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable

variable {I J : Type} [Fintype J] {F : Data I}

theorem eval_perm (hs : Symmetric F) (x : J → I) (c : J → ℂ)
    {P Q : List I} (h : P.Perm Q) (N : List I) (k : ℕ) :
    eval F x c P N k = eval F x c Q N k := by
  apply Finset.sum_congr rfl
  intro u _
  rw [hs.perm (h.append_left _) (List.Perm.refl N)]

theorem eval_smul (F : Data I) (x : J → I) (c : J → ℂ) (a : ℂ)
    (P N : List I) (k : ℕ) :
    eval F x (fun i => a * c i) P N k = a^k * eval F x c P N k := by
  rw [eval,eval,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_assoc]

theorem eval_const (F : Data I) (x : J → I) (c : J → ℂ) (N : List I) (k : ℕ)
    {b : ℂ} (hc : ∀ u : Fin k → J, F (List.ofFn (x ∘ u)) N = b) :
    eval F x c [] N k = (∑ i, c i)^k * b := by
  simp only [eval,List.append_nil,hc,Fintype.sum_pow,Finset.sum_mul]

/-- Binomial insertion of a multiple of the positive label y. -/
theorem eval_add_single [DecidableEq J] (hs : Symmetric F) (x : J → I)
    (c : J → ℂ) (y : J) (z : ℂ) (P N : List I) (n : ℕ) :
    eval F x (fun i => c i + if i = y then z else 0) P N n =
      ∑ i ∈ Finset.range (n+1), (n.choose i : ℂ) *
        (eval F x c (List.replicate i (x y) ++ P) N (n-i) * z^i) := by
  induction n generalizing P with
  | zero => simp [eval_zero]
  | succ k ih =>
    rw [eval_succ hs,Finset.sum_choose_succ_mul
      (fun i j => eval F x c (List.replicate i (x y) ++ P) N j * z^i) k]
    simp only [add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true,ih]
    apply congrArg₂ (· + ·)
    · simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [← tsub_add_eq_add_tsub hi',eval_succ hs,Finset.sum_mul,Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [eval_perm hs x c List.perm_middle]
      ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [List.replicate_succ,List.cons_append,eval_perm hs x c List.perm_middle,pow_succ]
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable

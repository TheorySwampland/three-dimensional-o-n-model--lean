module

public import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Backward extrapolation from separated lattice positions -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab

open Polynomial

private theorem backward (f : ℂ → ℂ) (x : ℂ) (m n : ℕ)
    (hf : (fwdDiff (1 : ℂ))^[n] f = 0) {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ j : ℕ, m ≤ j → j < m+n → ‖f (x+j)‖ ≤ B) :
    ‖f x‖ ≤ 3^(m+n)*B := by
  induction n generalizing f m x B with
  | zero =>
    change f = 0 at hf
    rw [hf, Pi.zero_apply, norm_zero]
    exact mul_nonneg (by positivity) hB
  | succ n ih =>
    induction m generalizing x with
    | zero =>
      have h := hg 0 le_rfl (by omega)
      rw [Nat.cast_zero, add_zero] at h
      exact h.trans (le_mul_of_one_le_left hB (one_le_pow₀ (by norm_num)))
    | succ m hm =>
      have h₁ : ‖f (x+1)‖ ≤ 3^(m+(n+1))*B := by
        apply hm
        intro j hj hk
        rw [show x+1+(j:ℂ) = x+↑(j+1 : ℕ) by push_cast; ring]
        exact hg _ (by omega) (by omega)
      have h₂ : ‖fwdDiff (1 : ℂ) f x‖ ≤ 3^(m+1+n)*(2*B) := by
        rw [Function.iterate_succ_apply] at hf
        refine ih _ x (m+1) hf (by positivity) ?_
        intro j hj hk
        unfold fwdDiff
        rw [show x+(j:ℂ)+1 = x+↑(j+1 : ℕ) by push_cast; ring, two_mul]
        exact (norm_sub_le _ _).trans
          (add_le_add (hg _ (by omega) (by omega)) (hg j hj (by omega)))
      have he : f x = f (x+1) - fwdDiff (1 : ℂ) f x := by
        rw [fwdDiff, sub_sub_cancel]
      rw [he]
      refine (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
      rw [show m+(n+1) = m+1+n by omega, ← Nat.add_assoc, pow_succ]
      exact le_of_eq (by ring)

/-- A polynomial known on an arithmetic progression can be extrapolated
to its origin by successively taking first differences. -/
theorem polynomial_origin (P : Polynomial ℂ) (c : ℂ) (m n : ℕ)
    (hP : P.natDegree ≤ n) {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ j : ℕ, m ≤ j → j ≤ m+n → ‖P.eval (c*j)‖ ≤ B) :
    ‖P.eval 0‖ ≤ 3^(m+n+1)*B := by
  let Q := P.comp (C c * X)
  have hQ : Q.natDegree < n+1 := by
    dsimp only [Q]
    rw [natDegree_comp]
    have hX : (C c * X).natDegree ≤ 1 := by
      simpa using natDegree_mul_le (p := C c) (q := (X : Polynomial ℂ))
    exact Nat.lt_succ_of_le ((Nat.mul_le_mul_left _ hX).trans (by rwa [Nat.mul_one]))
  have he := backward Q.eval 0 m (n+1) (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hQ) hB
  have hh : ∀ j : ℕ, m ≤ j → j < m+(n+1) → ‖Q.eval (0+(j:ℂ))‖ ≤ B := by
    intro j hj hk
    simpa only [Q, Polynomial.eval_comp, eval_mul, eval_C, eval_X, zero_add] using
      hg j hj (by omega)
  simpa only [Q, Polynomial.eval_comp, eval_mul, eval_C, eval_X, mul_zero, add_assoc] using he hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab
end

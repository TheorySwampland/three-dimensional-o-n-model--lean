module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.RealPair.Hyperbolic
import Mathlib.Tactic

/-! Summing one pendant sign gives an even hyperbolic factor on the
diagonal, and the odd response multiplying the pair at the neighbour elsewhere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.RealPair

open MeasureTheory Function Stiffness.Predict LeeYang Large
open scoped InnerProductSpace

variable {V : Type} [DecidableEq V] {J : V → V → ℝ} {i k x : V}

private def toggle (i : V) : (V → ℤˣ) ≃ (V → ℤˣ) :=
  Equiv.mulRight (fun j => if j = i then -1 else 1)

private theorem toggle_eq (i : V) (s : V → ℤˣ) (r : V → ℝ) :
    Wick.signed (toggle i s) r i = -Wick.signed s r i := by
  simp [Wick.signed, toggle]

private theorem toggle_ne (s : V → ℤˣ) (r : V → ℝ) (j : V) (hj : j ≠ i) :
    Wick.signed (toggle i s) r j = Wick.signed s r j := by
  simp [Wick.signed, toggle, hj]

variable [Fintype V]

private def term (J : V → V → ℝ) (i k : V) (r : V → ℝ) (s : V → ℤˣ) : ℝ :=
  Wick.signed s r i * Wick.signed s r k * Real.exp (Wick.energy J (Wick.signed s r))

private theorem term_add (hJ : ∀ u v, J u v = J v u) (hix : i ≠ x)
    (hj : ∀ v, J i v = if v = x then 1 else 0) (k : V) (r : V → ℝ) (s : V → ℤˣ) :
    term J i k r s + term J i k r (toggle i s) =
      2 * (r i ^ 2 * gain i k (r i * r x)) * (leg i k x (Wick.signed s r) *
        Real.exp (Wick.energy (cut J i) (Wick.signed s r))) := by
  have he : Wick.energy (cut J i) (Wick.signed (toggle i s) r) =
      Wick.energy (cut J i) (Wick.signed s r) := energy_congr (toggle_ne s r)
  simp only [term, energy_split hJ hix hj, toggle_eq, toggle_ne s r x hix.symm, he,
    neg_mul, Real.exp_add, leg, gain]
  by_cases hik : i = k
  · subst k
    have hf : Wick.signed s r i ^ 2 * Real.cosh (Wick.signed s r i * Wick.signed s r x) =
        r i ^ 2 * Real.cosh (r i * r x) := even_sign (s i) (s x) _ _
    simp only [ite_true, toggle_eq]
    rw [← hf, Real.cosh_eq]
    ring
  have hf : Wick.signed s r i * Real.sinh (Wick.signed s r i * Wick.signed s r x) =
      r i ^ 2 * response (r i * r x) * Wick.signed s r x := odd_sign (s i) (s x) _ _
  simp only [ite_eq_right hik, toggle_ne s r k (Ne.symm hik)]
  rw [Real.sinh_eq] at hf
  linear_combination (2 * Wick.signed s r k *
    Real.exp (Wick.energy (cut J i) (Wick.signed s r))) * hf

theorem pair_pendant (hJ : ∀ u v, J u v = J v u) (hix : i ≠ x)
    (hj : ∀ v, J i v = if v = x then 1 else 0) (k : V) (r : V → ℝ) :
    Wick.pair J i k r = r i ^ 2 * gain i k (r i * r x) *
      Wick.average (cut J i) (leg i k x) r := by
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun s _ => term_add hJ hix hj k r s)
  have ht := Equiv.sum_comp (toggle i) (term J i k r)
  simp only [Finset.sum_add_distrib, ht, ← Finset.mul_sum] at h
  change (∑ s, term J i k r s) / _ = _
  rw [Wick.average, ← mul_div_assoc]
  congr 1
  linarith only [h]

theorem leg_nonneg (hJ : ∀ u v, J u v = J v u) (hJ0 : ∀ u v, 0 ≤ J u v)
    (i k x : V) (r : V → ℝ) : 0 ≤ Wick.average (cut J i) (leg i k x) r := by
  by_cases h : i = k
  · unfold leg
    simp only [ite_eq_left h]
    exact (Wick.partition_pos r).le
  unfold leg
  simp only [ite_eq_right h]
  exact Wick.pair_nonneg (cut_symm hJ i) (cut_nonneg hJ0 i) x k r

theorem leg_congr (hix : i ≠ x) {r q : V → ℝ} (he : ∀ j, j ≠ i → r j = q j) (k : V) :
    Wick.average (cut J i) (leg i k x) r = Wick.average (cut J i) (leg i k x) q := by
  have hs (s : V → ℤˣ) (j : V) (hj : j ≠ i) : Wick.signed s r j = Wick.signed s q j := by
    rw [Wick.signed, Wick.signed, he j hj]
  rw [Wick.average, Wick.average]
  refine congrArg (· / 2 ^ Fintype.card V) (Finset.sum_congr rfl fun s _ => ?_)
  rw [energy_congr (hs s), leg, leg]
  by_cases h : i = k
  · simp [h]
  rw [hs s x hix.symm, hs s k (Ne.symm h)]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.RealPair
end

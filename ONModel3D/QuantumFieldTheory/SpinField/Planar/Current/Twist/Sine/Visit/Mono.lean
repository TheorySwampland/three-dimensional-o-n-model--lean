module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit.Reward

/-! Monotonicity only needs to hold on sets containing the physical
sites already inspected. For a nonempty horizon, these include the
next site before its holding interval has been integrated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit

open StatisticalMechanics Susceptibility.Average Transfer
open NonGaussian.Bridge.Sector (update_nonneg update_le)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {R : Rotor V E} {F G : Reward V} {q : V → ℝ}

theorem mono_step (n : ℕ) (P : Finset V) (x : V) (hq : 0 ≤ q)
    (he : F (insert x P) x ≤ G (insert x P) x)
    (hh : ∀ y, R.base.jump x y ≠ 0 → ∀ r, 0 ≤ r → r ≤ q x →
      value R n (insert x P) y F (Function.update q x r) ≤
        value R n (insert x P) y G (Function.update q x r)) :
    value R (n+1) P x F q ≤ value R (n+1) P x G q := by
  rw [value_succ,value_succ]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (div_nonneg (R.field _) zero_le_two))
    (hold_nonneg _ _ hq fun r _ _ => (R.Z_pos r).le)) (Row.step_local R x hq hh)

theorem mono (n : ℕ) (P : Finset V) (x : V) (hq : 0 ≤ q)
    (h : ∀ T, P ⊆ T → ∀ y, F T y ≤ G T y) :
    value R n P x F q ≤ value R n P x G q := by
  induction n generalizing P x q with
  | zero =>
    rw [value_zero,value_zero]
    exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (h P le_rfl y)
      (Row.endpoint_nonneg R hq x y)
  | succ n ih =>
    have hi := Finset.subset_insert x P
    exact mono_step n P x hq (h _ hi x) fun y _ _ hr _ =>
      ih _ y (update_nonneg hq x hr) (fun T ht => h T (hi.trans ht))

theorem mono_succ (n : ℕ) (P : Finset V) (x : V) (hq : 0 ≤ q)
    (h : ∀ T, insert x P ⊆ T → ∀ y, F T y ≤ G T y) :
    value R (n+1) P x F q ≤ value R (n+1) P x G q :=
  mono_step n P x hq (h _ le_rfl x) fun y _ _ hr _ =>
    mono _ _ y (update_nonneg hq x hr) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Difference.Bound
import Mathlib.Tactic.Linarith

/-! A two-variable difference estimate without regularity of the pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Difference


open Set
open scoped fwdDiff

variable {E : Type*} [NormedAddCommGroup E] {x y : ℕ → E}
    {n k m : ℕ} {A B : ℝ}

def Split (b : E → E → ℝ) (S : Set E) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ u ∈ S, ∀ v ∈ S, b x y - b u v = b (x-u) y + b u (y-v)

variable {S : Set E} {b : E → E → ℝ}

theorem Split.estimate (h : Split b S) (x y : ℕ → E) (k : ℕ)
    (hi : ∀ u ∈ S, ∀ v ∈ S, u-v ∈ S)
    (hx : ∀ i, x i ∈ S) (hy : ∀ i, y i ∈ S)
    (he : ∀ i j a c : ℕ, i+j = k → a+i ≤ k → c+j ≤ k →
      |b ((fwdDiff (1:ℕ))^[i] x a) ((fwdDiff (1:ℕ))^[j] y c)| ≤ B) :
    |(fwdDiff (1:ℕ))^[k] (fun i => b (x i) (y i)) 0| ≤ 2^k*B := by
  induction k generalizing x y with
  | zero => simpa using he 0 0 0 0 rfl le_rfl le_rfl
  | succ k ih =>
    have h₁ := ih ((fwdDiff (1:ℕ)) x) (fun i => y (i+1))
      (fun _ => hi _ (hx _) _ (hx _)) (fun _ => hy _) (by
        intro i j a c hh hi hj
        rw [← Function.iterate_succ_apply,fwdDiff_iter_comp_add]
        exact he _ _ _ _ (by omega) (by omega) (by omega))
    have h₂ := ih x ((fwdDiff (1:ℕ)) y) hx (fun _ => hi _ (hy _) _ (hy _)) (by
      intro i j a c hh hi hj
      rw [← Function.iterate_succ_apply]
      exact he _ _ _ _ (by omega) (by omega) (by omega))
    have h₃ : (fwdDiff (1:ℕ)) (fun i => b (x i) (y i)) =
        (fun i => b ((fwdDiff (1:ℕ)) x i) (y (i+1))) + (fun i => b (x i) ((fwdDiff (1:ℕ)) y i)) :=
      funext fun _ => h _ (hx _) _ (hy _) _ (hx _) _ (hy _)
    rw [Function.iterate_succ_apply,h₃,fwdDiff_iter_add,Pi.add_apply,pow_succ',mul_assoc,two_mul]
    exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

theorem closed (hi : ∀ u ∈ S, ∀ v ∈ S, u-v ∈ S) (hx : ∀ i, x i ∈ S) (a i : ℕ) :
    (fwdDiff (1:ℕ))^[i] x a ∈ S := by
  induction i generalizing a with
  | zero => exact hx _
  | succ i ih =>
    rw [Function.iterate_succ_apply',fwdDiff]
    exact hi _ (ih _) _ (ih _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Difference
end

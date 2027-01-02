module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Scope.Span
import Mathlib.Tactic.Linarith

/-! Telescope over the exact complete-cell sizes, retaining the same final error for all choices of containment witnesses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Scope

open Filter Asymptotics
open Meet (PositiveScale window)
open Actual.Ancestor.Horizon (Wide)
open Actual.Ancestor.Shift.Scale (Bounded Rapid radius bounded_radius rapid_radius constant positive)
open Real (exp)
open scoped Topology

variable {l g : Filter ℕ} {w J a : ℕ → ℝ} {R S j : ℕ → ℕ}
    {b m d P : ℕ}

open Recovery.Layer.Band.Tree (combine le_combine)

variable {B t v n e u r R₀ S₀ : ℕ} {D : ℝ}
    (h : Span m B P t v n e u r R₀ S₀) (hB : 2 ≤ B)

include h hB in
theorem room_at {i : ℕ} (hi : i ≤ t) :
    n ≤ reach m t e i+r ∧ reach m t e i+r ≤ S₀ := by
  obtain ⟨h₀,h₁⟩ := h.locate i hi
  have h₂ := (Nat.mul_le_mul_right _ hB).trans (h₁.trans h.available)
  have h₃ := h.small
  have h₄ := h.square
  omega

def Adjacent (m B t e u : ℕ) (D : ℝ)
    (f : ℕ → ∀ M : ℕ, n ≤ M+r → M+r ≤ S₀ → ℝ) :=
  ∀ i < t, ∀ M ≥ e, B*M ≤ u →
    ∀ (hn : n ≤ combine M m+r) (hs : combine M m+r ≤ S₀)
      (hn' : n ≤ M+r) (hs' : M+r ≤ S₀),
      |f i (combine M m) hn hs - f (i+1) M hn' hs'| ≤ D

include h hB in
theorem telescope {f : ℕ → ∀ M : ℕ, n ≤ M+r → M+r ≤ S₀ → ℝ}
    (hf : Adjacent m B t e u D f)
    (h₀ : n ≤ reach m t e 0+r) (h₁ : reach m t e 0+r ≤ S₀)
    (h₂ : n ≤ e+r) (h₃ : e+r ≤ S₀) :
    |f 0 (reach m t e 0) h₀ h₁ - f t e h₂ h₃| ≤ (t:ℝ)*D := by
  have he : ∀ i ≤ t, ∀ a b, |f 0 (reach m t e 0) h₀ h₁ -
      f i (reach m t e i) a b| ≤ (i:ℝ)*D := by
    intro i hi
    induction i with
    | zero =>
      intro a b
      simp only [sub_self,abs_zero,Nat.cast_zero,zero_mul,le_refl]
    | succ i ih =>
      intro a b
      have hi' := Nat.le_of_succ_le hi
      obtain ⟨h₄,h₅⟩ := room_at h hB hi'
      have hu := h.locate (i+1) hi
      have hnext : |f i (reach m t e i) h₄ h₅ - f (i+1) (reach m t e (i+1)) a b| ≤ D := by
        revert h₄ h₅
        rw [step hi m e]
        exact fun x y => hf _ hi _ hu.1 hu.2 x y a b
      rw [Nat.cast_succ,add_mul,one_mul]
      exact (abs_sub_le ..).trans (add_le_add (ih hi' h₄ h₅) hnext)
  have ht := he t le_rfl
  rw [finish] at ht
  exact ht h₂ h₃

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Scope
end

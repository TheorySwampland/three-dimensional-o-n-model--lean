module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Guard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Reindex matched pairs and then average their readings. An
exception for the average is an exception for one of the finitely
many transformed tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

open Finset
open scoped Classical

variable {X Y Γ : Type*} [Fintype X] [Fintype Γ] {p q : X → ℝ} {r : X → Y} {D η E : ℝ}
    {G : X → Prop} {F : X → ℝ} {ξ : X → X → ℝ}

theorem Joined.reindex (h : Joined p q r D ξ) (e : X ≃ X)
    (hp : ∀ x, p (e x) = p x) (hq : ∀ x, q (e x) = q x)
    (hr : ∀ x z, r x = r z → r (e x) = r (e z)) :
    Joined p q r D (fun x z => ξ (e.symm x) (e.symm z)) := by
  refine ⟨fun x z => h.nonneg _ _, ?_, ?_, ?_⟩
  · intro x z hx
    simpa only [Equiv.apply_symm_apply] using hr _ _ (h.common _ _ hx)
  · intro x
    have he := hp (e.symm x)
    rw [Equiv.apply_symm_apply] at he
    rw [Equiv.sum_comp e.symm (fun z => ξ (e.symm x) z), he]
    exact h.left _
  intro z
  have he := hq (e.symm z)
  rw [Equiv.apply_symm_apply] at he
  rw [Equiv.sum_comp e.symm (fun x => ξ x (e.symm z)), he]
  exact h.right _

theorem Guarded.reindex (h : Guarded p q r D G F η E) (e : X ≃ X)
    (hp : ∀ x, p (e x) = p x) (hq : ∀ x, q (e x) = q x)
    (hr : ∀ x z, r x = r z → r (e x) = r (e z))
    (hG : ∀ x, G x → G (e x)) : Guarded p q r D G (F ∘ e) η E := by
  intro ζ hζ hz
  have hu (x z : X) (h₀ : ζ (e.symm x) (e.symm z) ≠ 0) : G x ∧ G z := by
    obtain ⟨h₁,h₂⟩ := hz _ _ h₀
    simpa only [Equiv.apply_symm_apply] using And.intro (hG _ h₁) (hG _ h₂)
  refine le_trans (le_of_eq ?_) (h _ (hζ.reindex e hp hq hr) hu)
  unfold pairCost
  refine Fintype.sum_equiv e _ _ fun x => Fintype.sum_equiv e _ _ fun z => ?_
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

/-- Arithmetic mean of a finite family of functions. -/
def meanOf (f : Γ → X → ℝ) (x : X) := (Fintype.card Γ : ℝ)⁻¹ * ∑ g, f g x

variable [Nonempty Γ]

omit [Fintype X] in
theorem meanOf_le {f : Γ → X → ℝ} {x z : X} (h : ∀ g, f g x - f g z ≤ η) :
    meanOf f x - meanOf f z ≤ η := by
  have hc : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.mpr Fintype.card_pos
  rw [meanOf, meanOf, ← mul_sub, ← sum_sub_distrib, inv_mul_le_iff₀ hc]
  exact (sum_le_card_nsmul _ _ η fun g _ => h g).trans_eq (by rw [card_univ, nsmul_eq_mul])

theorem Guarded.mean {f : Γ → X → ℝ} (h : ∀ g, Guarded p q r D G (f g) η E) :
    Guarded p q r D G (meanOf f) η (Fintype.card Γ * E) := by
  intro ζ hζ hG
  let U (g : Γ) (x z : X) := η < f g x - f g z
  have hu (x z : X) :
      (if η < meanOf f x - meanOf f z then ζ x z else 0) ≤
        ∑ g, if U g x z then ζ x z else 0 := by
    have hn (g : Γ) (_ : g ∈ univ) : 0 ≤ (if U g x z then ζ x z else 0) := by
      split
      · exact hζ.nonneg x z
      exact le_rfl
    split
    next he =>
      have hx : ∃ g, U g x z := by
        by_contra! h'
        exact he.not_ge (meanOf_le fun g => le_of_not_gt (h' g))
      obtain ⟨g, hg⟩ := hx
      exact (ite_eq_left hg).symm.le.trans (single_le_sum hn (mem_univ g))
    exact sum_nonneg hn
  refine le_trans (sum_le_sum fun x _ => sum_le_sum fun z _ => hu x z) ?_
  have he (x : X) : (∑ z, ∑ g, if U g x z then ζ x z else 0) =
      ∑ g, ∑ z, if U g x z then ζ x z else 0 := sum_comm
  simp_rw [he]
  rw [sum_comm]
  exact (sum_le_card_nsmul _ _ E fun g _ => h g ζ hζ hG).trans_eq
    (by rw [card_univ, nsmul_eq_mul])

omit [Fintype X] [Nonempty Γ] in
theorem meanOf_sub {f g : Γ → X → ℝ} (x : X) :
    meanOf (fun a y => f a y - g a y) x = meanOf f x - meanOf g x := by
  rw [meanOf, sum_sub_distrib, mul_sub]
  rfl

omit [Fintype X] in
theorem meanOf_const (F : X → ℝ) (x : X) : meanOf (fun _ : Γ => F) x = F x := by
  have hc : (Fintype.card Γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [meanOf, sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end

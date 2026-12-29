module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Layer.Bond
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Sum

/-! An involution exchanging two spatial halves identifies a layer
configuration with two configurations on the same half. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Layer

open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time.Light.Slab

variable {X : Type}

/-- The sites belonging to the first half. -/
abbrev Half (side : X → Bool) := {x : X // side x = false}

section

variable (side : X → Bool) (rev : X ≃ X)
    (hs : ∀ x, side (rev x) = !side x) (hr : Function.Involutive rev)

private def otherHalf : Half side ≃ {x : X // ¬side x = false} where
  toFun x := ⟨rev x, by rw [hs, x.property]; decide⟩
  invFun x := ⟨rev x, by rw [hs, Bool.eq_true_of_not_eq_false x.property]; rfl⟩
  left_inv x := Subtype.ext (hr x)
  right_inv x := Subtype.ext (hr x)

private def sites : Half side ⊕ Half side ≃ X :=
  (Equiv.sumCongr (Equiv.refl _) (otherHalf side rev hs hr)).trans
    (Equiv.sumCompl fun x => side x = false)

end

def unfoldPair (σ : Type) (side : X → Bool) (rev : X ≃ X)
    (hs : ∀ x, side (rev x) = !side x) (hr : Function.Involutive rev) :
    ((Half side → σ) × (Half side → σ)) ≃ (X → σ) :=
  (Equiv.sumArrowEquivProdArrow _ _ σ).symm.trans
    ((sites side rev hs hr).arrowCongr (Equiv.refl σ))

theorem unfold_left (σ : Type) (side : X → Bool) (rev : X ≃ X)
    (hs : ∀ x, side (rev x) = !side x) (hr : Function.Involutive rev)
    (u : (Half side → σ) × (Half side → σ)) (x : Half side) :
    unfoldPair σ side rev hs hr u x.val = u.1 x := by
  have hx : sites side rev hs hr (Sum.inl x) = x.val := rfl
  change Sum.elim u.1 u.2 ((sites side rev hs hr).symm x.val) = u.1 x
  rw [← hx, Equiv.symm_apply_apply]
  rfl

theorem unfold_right (σ : Type) (side : X → Bool) (rev : X ≃ X)
    (hs : ∀ x, side (rev x) = !side x) (hr : Function.Involutive rev)
    (u : (Half side → σ) × (Half side → σ)) (x : Half side) :
    unfoldPair σ side rev hs hr u (rev x.val) = u.2 x := by
  have hx : sites side rev hs hr (Sum.inr x) = rev x.val := rfl
  change Sum.elim u.1 u.2 ((sites side rev hs hr).symm (rev x.val)) = u.2 x
  rw [← hx, Equiv.symm_apply_apply]
  rfl

variable [Fintype X]

theorem product_split (side : X → Bool) (rev : X ≃ X)
    (hs : ∀ x, side (rev x) = !side x) (hr : Function.Involutive rev) (f : X → ℝ) :
    (∏ x, f x) = (∏ i : Half side, f i.val) * (∏ i : Half side, f (rev i.val)) := by
  have hl (x : Half side) : sites side rev hs hr (Sum.inl x) = x.val := rfl
  have hh (x : Half side) : sites side rev hs hr (Sum.inr x) = rev x.val := rfl
  simpa only [Fintype.prod_sum_type, hl, hh] using (Equiv.prod_comp (sites side rev hs hr) f).symm

theorem vertical_split (n : ℕ) (side : X → Bool) (rev : X ≃ X)
    (hs : ∀ x, side (rev x) = !side x) (hr : Function.Involutive rev)
    (u v : (Half side → Angular.Bits n) × (Half side → Angular.Bits n)) :
    Kernel.vertical betaChi (Angular.canonical n) (unfoldPair _ side rev hs hr u)
        (unfoldPair _ side rev hs hr v) =
      Kernel.vertical betaChi (Angular.canonical n) u.1 v.1 *
        Kernel.vertical betaChi (Angular.canonical n) u.2 v.2 := by
  simp only [Kernel.vertical]
  rw [product_split side rev hs hr]
  simp only [unfold_left, unfold_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Layer
end

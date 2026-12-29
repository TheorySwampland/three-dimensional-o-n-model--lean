module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Double.Basic

/-! Compatibility of the positive spatial edges when assembling two doubled boards. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint

open Balance.Heat.Board
open Scaling.Equator.Loop.Time.Light.Slab

variable {X Y Z : Type}

structure Compatible (d : Double X) (e : Double Y) (f : Fin 2 → Z → Z)
    (E : d.Site ⊕ e.Site ≃ Z) (γ : ∀ j, d.Cut j ≃ e.Cut j) : Prop where
  side : ∀ j (x : d.Cut j), e.side (γ j x).val = !d.side x.val
  left : ∀ j (x : d.Site),
    f j (E (.inl x)) =
      if h : d.side (d.step j x.val) ≠ d.side x.val then
        E (.inr (e.bind j (γ j ⟨x.val,h⟩)))
      else E (.inl (d.origin (d.step j x.val)))
  right : ∀ j (y : e.Site),
    f j (E (.inr y)) =
      if h : e.side (e.step j y.val) ≠ e.side y.val then
        E (.inl (d.bind j ((γ j).symm ⟨y.val,h⟩)))
      else E (.inr (e.origin (e.step j y.val)))

variable {d : Double X} {e : Double Y}

def state (n : ℕ) (E : d.Site ⊕ e.Site ≃ Z) : d.SpinTable n × e.SpinTable n ≃ (Z → Angular.Bits n) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans (Equiv.arrowCongr E (Equiv.refl _))

@[simp] theorem state_left (n : ℕ) (E : d.Site ⊕ e.Site ≃ Z)
    (u : d.SpinTable n × e.SpinTable n) (x : d.Site) :
    state n E u (E (.inl x)) = u.1 x := by
  simp [state]
  rfl

@[simp] theorem state_right (n : ℕ) (E : d.Site ⊕ e.Site ≃ Z)
    (u : d.SpinTable n × e.SpinTable n) (y : e.Site) :
    state n E u (E (.inr y)) = u.2 y := by
  simp [state]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint
end

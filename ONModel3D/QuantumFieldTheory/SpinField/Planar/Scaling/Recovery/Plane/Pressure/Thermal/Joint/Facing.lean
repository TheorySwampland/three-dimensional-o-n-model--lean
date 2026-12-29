module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Whole.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Port.Basic
import Mathlib.Tactic.FinCases

/-! Match the two open ends of each bond of the original torus.
The two doubled boards see opposite sides of the bond, so their
transverse indices are reversed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint

open Balance.Heat.Board.Pillow (surface)
open Balance.Heat.Board.Pillow.Port (cut_iff)
open Pillow (Tile target shape gluing)

variable {N : ℕ+} (W H : ZMod N.val → ℕ+)
variable {A B : Finset (Tile N)} (h : ∀ p, p ∈ B ↔ p ∉ A)

include h in
theorem complementary : ∀ p, p ∈ A ↔ p ∉ B := by
  intro p
  rw [h, not_not]

theorem target_return (j : Fin 2) (s : Bool) (p : Tile N) :
    target j true (!s) (target j true s p) = p := by
  cases s <;> fin_cases j <;> simp [target,add_assoc]

theorem target_width (j : Fin 2) (s : Bool) (p : Tile N) {k : Fin 2} (hk : k ≠ j) :
    fullShape W H (target j true s p) k = fullShape W H p k := by
  fin_cases j <;> fin_cases k <;> first | exact (hk rfl).elim | simp [target,fullShape]

def facingTile (j : Fin 2) (x : (surface W H A).Cut j) : ↥B × Bool :=
  (⟨target j true x.val.tile.2 x.val.tile.1.val,
    (h _).mpr ((cut_iff W H A j x.val).mp x.property).2⟩, !x.val.tile.2)

theorem facing_width (j : Fin 2) (x : (surface W H A).Cut j)
    {k : Fin 2} (hk : k ≠ j) :
    shape W H B (facingTile W H h j x) k = shape W H A x.val.tile k :=
  target_width W H j x.val.tile.2 x.val.tile.1.val hk

def facing (j : Fin 2) (x : (surface W H A).Cut j) : (surface W H B).Cut j := by
  let z : Cell (shape W H B) :=
    { tile := facingTile W H h j x
      coord := fun k =>
        if k = j then ((shape W H B (facingTile W H h j x) k).val : ℤ) - 1
        else flip true (shape W H A x.val.tile k).val (x.val.coord k)
      valid := fun k => by
        by_cases hk : k = j
        · rw [ite_eq_left hk]
          have := (shape W H B (facingTile W H h j x) k).pos
          omega
        rw [ite_eq_right hk,facing_width W H h j x hk]
        exact flip_valid _ (x.val.valid k) }
  refine ⟨z, (cut_iff W H B j z).mpr ⟨?_,?_⟩⟩
  · simp only [z,ite_true,sub_add_cancel]
  · change target j true (!x.val.tile.2)
      (target j true x.val.tile.2 x.val.tile.1.val) ∉ B
    rw [target_return]
    exact (complementary h _).mp x.val.tile.1.property

theorem facing_tile (j : Fin 2) (x : (surface W H A).Cut j) :
    (facing W H h j x).val.tile = facingTile W H h j x := rfl

theorem facing_coord (j : Fin 2) (x : (surface W H A).Cut j)
    {k : Fin 2} (hk : k ≠ j) :
    (facing W H h j x).val.coord k =
      flip true (shape W H A x.val.tile k).val (x.val.coord k) :=
  ite_eq_right hk

theorem facing_inverse (j : Fin 2) (x : (surface W H A).Cut j) :
    facing W H (complementary h) j (facing W H h j x) = x := by
  let z := facing W H (complementary h) j (facing W H h j x)
  have ht : z.val.tile = x.val.tile :=
    Prod.ext (Subtype.ext (target_return j x.val.tile.2 x.val.tile.1.val))
      (Bool.not_not x.val.tile.2)
  refine Subtype.ext (Cell.ext ht fun k => ?_)
  by_cases hk : k = j
  · subst k
    have hz := ((cut_iff W H A j z.val).mp z.property).1
    rw [ht] at hz
    exact add_right_cancel (hz.trans ((cut_iff W H A j x.val).mp x.property).1.symm)
  rw [facing_coord W H (complementary h) j _ hk, facing_coord W H h j x hk,
    facing_tile, facing_width W H h j x hk]
  exact flip_involutive true _ _

def pairing (j : Fin 2) : (surface W H A).Cut j ≃ (surface W H B).Cut j where
  toFun := facing W H h j
  invFun := facing W H (complementary h) j
  left_inv := facing_inverse W H h j
  right_inv := facing_inverse W H (complementary h) j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint
end

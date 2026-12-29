module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Strip.Port
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Whole.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Column.Layer.Definition
import Mathlib.Logic.Equiv.Prod

/-! The one-sided sites and port configurations agree with the rectangular
open column, with its two boundary lines in their original order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle

open Balance.Heat.Board
open Scaling.Equator.Loop.Time.Light.Slab

def stripLayerIndex (m L : ℕ+) : (strip m L).Site ≃ Flat.Section m L :=
  (stripSite m L).trans ((Joint.residueFin m.val).symm.prodCongr (Equiv.refl _))

theorem stripLayerIndex_apply (m L : ℕ+) (x : (strip m L).Site) :
    stripLayerIndex m L x = ((x.val.1.val : ZMod m.val),x.val.2) := rfl

theorem stripLayerIndex_symm_apply (m L : ℕ+) (x : Flat.Section m L) :
    ((stripLayerIndex m L).symm x).val = ((x.1.val : ZMod (2*m:ℕ+).val),x.2) := rfl

def stripTableEquiv (n : ℕ) (m L : ℕ+) : Flat.Layer n m L ≃ (strip m L).SpinTable n :=
  Equiv.arrowCongr (stripLayerIndex m L).symm (Equiv.refl _)

def stripFaceIndex (m L : ℕ+) : (strip m L).Cut 0 ≃ Fin 2 × ZMod L.val :=
  (stripCutZero m L).trans (finTwoEquiv.symm.prodCongr (Equiv.refl _))

def stripMarkEquiv (n : ℕ) (m L : ℕ+) : Balance.Joint.Column.Layer.Face n L ≃
    ((strip m L).Ports n 1 × (strip m L).Ports n 0) :=
  let e : (strip m L).Ports n 1 ≃ PUnit.{1} :=
    (Equiv.arrowCongr (stripCutOne m L) (Equiv.refl (Angular.Bits n))).trans
    (Equiv.emptyArrowEquivPUnit (Angular.Bits n))
  (Equiv.punitProd _).symm.trans
    (e.symm.prodCongr (Equiv.arrowCongr (stripFaceIndex m L).symm (Equiv.refl _)))

theorem stripLast_cast (m : ℕ+) : ((stripLast m).val : ZMod m.val) = -1 := by
  change ((m.val-1 : ℕ) : ZMod m.val) = -1
  rw [Nat.cast_sub m.pos, ZMod.natCast_self, Nat.cast_one, zero_sub]

theorem strip_bind_index (m L : ℕ+) (x : (strip m L).Cut 0) :
    stripLayerIndex m L ((strip m L).bind 0 x) = Balance.Joint.Column.Layer.bind m L (stripFaceIndex m L x) := by
  obtain ⟨⟨b,y⟩,rfl⟩ := (stripCutZero m L).symm.surjective x
  have hi : stripFaceIndex m L ((stripCutZero m L).symm (b,y)) = (finTwoEquiv.symm b,y) :=
    congrArg (fun t => (finTwoEquiv.symm t.1,t.2)) ((stripCutZero m L).apply_symm_apply (b,y))
  rw [hi]
  unfold stripLayerIndex
  rw [Equiv.trans_apply,strip_bind]
  cases b
  · change (((0 : Fin m.val).val : ZMod m.val),y) = (0,y)
    rw [Fin.val_zero,Nat.cast_zero]
  · change (((stripLast m).val : ZMod m.val),y) = (-1,y)
    exact Prod.ext (stripLast_cast m) rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle
end

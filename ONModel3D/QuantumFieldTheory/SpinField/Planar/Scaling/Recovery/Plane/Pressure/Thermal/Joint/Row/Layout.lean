module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Definition
import Mathlib.Logic.Equiv.Sum

/-! Coordinates of the four unrolled columns on the full periodic section. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row

open _root_.Matrix
open Scaling.Equator.Loop.Time.Light.Slab
open Balance.Heat.Board.Pillow.Tile (even odd)
open Pressure.Thermal.Pillow (alternate)
open scoped Classical Kronecker

open Pressure.Thermal.Pillow (FourIndex)
variable (d a y : ℕ+)

private def order : (Bool ⊕ Bool) ≃ FourIndex :=
  Equiv.ofBijective (Sum.elim even odd)
    ⟨by decide,by decide⟩

private def widths : Bool ⊕ Bool → Type :=
  Sum.elim (fun _ => ZMod d.val) (fun _ => ZMod a.val)

private theorem width_even (t : Bool) : d.val = (alternate d a (even t)).val := by
  cases t <;> simp [even]

private theorem width_odd (t : Bool) : a.val = (alternate d a (odd t)).val := by
  cases t <;> simp [odd]

private def cell (i : Bool ⊕ Bool) : widths d a i ≃ ZMod (alternate d a (order i)).val :=
  match i with
  | .inl t => (ZMod.ringEquivCongr (width_even d a t)).toEquiv
  | .inr t => (ZMod.ringEquivCongr (width_odd d a t)).toEquiv

private def address :
    ((Bool × ZMod d.val) ⊕ (Bool × ZMod a.val)) ≃ ZMod (length (alternate d a)).val :=
  (Equiv.sumCongr (Equiv.sigmaEquivProd Bool (ZMod d.val)).symm
      (Equiv.sigmaEquivProd Bool (ZMod a.val)).symm).trans
    ((Equiv.sumSigmaDistrib (widths d a)).symm.trans
      ((Equiv.sigmaCongr order (cell d a)).trans (axisEquiv (alternate d a))))

def layout : Side d y ⊕ Side a y ≃ World d a y :=
  (Equiv.sumCongr (Equiv.prodAssoc Bool (ZMod d.val) (ZMod y.val)).symm
    (Equiv.prodAssoc Bool (ZMod a.val) (ZMod y.val)).symm).trans <|
    (Equiv.sumProdDistrib _ _ _).symm.trans ((address d a).prodCongr (Equiv.refl _))

@[simp] theorem layout_left (p : Side d y) :
    layout d a y (.inl p) = left d a y p := by
  rcases p with ⟨t,x,z⟩
  refine Prod.ext ?_ rfl
  change axisEquiv (alternate d a) ⟨even t,ZMod.ringEquivCongr (width_even d a t) x⟩ =
    (offset (alternate d a) (even t).val : ZMod (length (alternate d a)).val) + x.val
  rw [axis_apply,ZMod.ringEquivCongr_val,Nat.cast_add]

@[simp] theorem layout_right (p : Side a y) :
    layout d a y (.inr p) = right d a y p := by
  rcases p with ⟨t,x,z⟩
  refine Prod.ext ?_ rfl
  change axisEquiv (alternate d a) ⟨odd t,ZMod.ringEquivCongr (width_odd d a t) x⟩ =
    (offset (alternate d a) (odd t).val : ZMod (length (alternate d a)).val) + x.val
  rw [axis_apply,ZMod.ringEquivCongr_val,Nat.cast_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row
end

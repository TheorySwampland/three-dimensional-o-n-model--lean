module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Shift.Margin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Transport.Position
public import Mathlib.Data.List.Forall2

/-! The two roundings preserve every reference and color. Store
the stronger two-site bound before converting it to the margin
of the finite shift argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align

open Critical Network
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Survey (Index)
open scoped Classical

abbrev Nearby := Reconcile.Transport.Near

variable {u v : List Signal.Mark} (h : List.Forall₂ Nearby u v)

def order (h : List.Forall₂ Nearby u v) : Index v ≃ Index u :=
  finCongr h.length_eq.symm

theorem entry (i : Index v) : Nearby (u.get (order h i)) (v.get i) :=
  h.get (i := i.val) (order h i).isLt i.isLt

theorem close (m : ℕ) (h : List.Forall₂ Nearby u v) :
    List.Forall₂ (Reconcile.Shift.Close m) u v :=
  h.imp fun _ _ ha => ⟨ha.1,ha.2.trans ((by norm_num : (2:ℝ) ≤ 4).trans
    (le_mul_of_one_le_right (by norm_num) (Nat.one_le_cast.mpr (width_pos m))))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align
end

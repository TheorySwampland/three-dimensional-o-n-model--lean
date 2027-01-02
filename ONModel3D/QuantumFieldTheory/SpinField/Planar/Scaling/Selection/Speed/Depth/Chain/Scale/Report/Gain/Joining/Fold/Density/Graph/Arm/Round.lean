module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Shift.Mark
public import Mathlib.Data.List.Forall2
import Mathlib.Tactic.FieldSimp

/-! The center may be any true point in the cell. Splitting the
rounding into the cell of the center and the local displacement
changes every coordinate by at most one. Neither the unit nor the
color is rounded twice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb

open Critical Network Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Reconcile
open scoped Classical

variable {κ : Type} [Fintype κ] {b : Book κ} {n : ℕ}

def tied (F : Frame κ) (b : Book κ) (z z₀ : Point 2) (d r : Spacing) (n : ℕ)
    (a : Leg) : Signal.Mark :=
  if known F b z d r n a then
    (Collision.cell d (z-z₀) + Collision.cell d (a.1-z),(lattice d z₀ a).2)
  else lattice d z₀ a

theorem tied_label (F : Frame κ) (z z₀ : Point 2) (d r : Spacing) (x : Location.Index b n) :
    tied F b z z₀ d r n (shift z (Location.label F d r x)) =
      Relay.Layout.mark (Collision.cell d (z-z₀)) b.unit (Relay.Layout.level F.ratio r x.index) x.point x.color := by
  have h : known F b z d r n (shift z (Location.label F d r x)) := ⟨x,(shift_back _ _).symm⟩
  let v := Relay.Layout.level F.ratio r x.index
  rw [tied,ite_eq_left h]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · change _ + Collision.cell d (z+(0+(d.val*v.val) • x.point)-z) =
      _ + Collision.cell (Relay.Layout.mesh v) x.point
    rw [zero_add,add_sub_cancel_left]
    refine congrArg (_ + ·) (funext fun i => ?_)
    change ⌊((d.val*v.val)*x.point i)/d.val⌋ = ⌊x.point i/v.val⁻¹⌋
    congr 1
    field_simp [d.property.ne',v.property.ne']
  change ⌊(b.unit.val * (d.val*v.val))/d.val⌋₊ = ⌊b.unit.val * v.val⌋₊
  congr 1
  field_simp [d.property.ne']

theorem tied_error (F : Frame κ) (b : Book κ) (z z₀ : Point 2) (d r : Spacing) (n : ℕ)
    (a : Leg) :
    (tied F b z z₀ d r n a).2 = (lattice d z₀ a).2 ∧
    ‖(tied F b z z₀ d r n a).1 - (lattice d z₀ a).1‖ ≤ 1 := by
  rw [tied]
  split
  · refine ⟨rfl,(pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => ?_⟩
    change ‖(⌊(z k-z₀ k)/d.val⌋ + ⌊(a.1 k-z k)/d.val⌋) - ⌊(a.1 k-z₀ k)/d.val⌋‖ ≤ 1
    rw [Int.norm_eq_abs]
    have h := Int.floor_add_eq_or ((z k-z₀ k)/d.val) ((a.1 k-z k)/d.val)
    rw [← add_div,add_comm (z k-z₀ k),sub_add_sub_cancel] at h
    have hu : |(⌊(z k-z₀ k)/d.val⌋ + ⌊(a.1 k-z k)/d.val⌋) - ⌊(a.1 k-z₀ k)/d.val⌋| ≤ (1:ℤ) := by
      rw [abs_le]
      omega
    exact_mod_cast hu
  simp

theorem tied_list (F : Frame κ) (b : Book κ) (z z₀ : Point 2) (d r : Spacing) (n m : ℕ)
    (w : List Leg) :
    List.Forall₂ (Shift.Close m) (w.map (tied F b z z₀ d r n)) (w.map (lattice d z₀)) := by
  rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same]
  intro a _
  have h := tied_error F b z z₀ d r n a
  exact ⟨h.1,h.2.trans ((by norm_num : (1:ℝ) ≤ 4).trans
    (le_mul_of_one_le_right (by norm_num) (Nat.one_le_cast.mpr (width_pos m))))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb
end

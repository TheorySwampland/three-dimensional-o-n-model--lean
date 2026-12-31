module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Carrier

/-! Rewriting a centred singleton as an ordinary slot is
an isometry. It keeps the support and all leg coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support

open Filter
open scoped Topology


open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Network.Flow.Slot (price price_pos Mass Local ValidLocal)
open Letter.Period.Magnetic (N)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r s : ℝ} {X Y : Finset Site} {n : ℕ}

def slot (x : Fiber F u r {0}) : Local F u := ⟨x.val,origin.mp x.property⟩

def single (r : ℝ) (x : Local F u) : Fiber F u r {0} :=
  ⟨x.val,origin.mpr x.property⟩

theorem measurable_slot : Measurable (slot (F := F) (u := u) (r := r)) :=
  measurable_subtypeVal.subtype_mk

theorem measurable_single : Measurable (single (F := F) (u := u) r) :=
  measurable_subtypeVal.subtype_mk

def toSlot (r : ℝ) : Space F u r {0} →L[ℝ] Mass F u := N.reindex slot measurable_slot

def toSingle (r : ℝ) : Mass F u →L[ℝ] Space F u r {0} :=
  N.reindex (single r) measurable_single

theorem toSlot_single (x : Mass F u) : toSlot r (toSingle r x) = x := by
  rw [toSlot,toSingle,N.reindex_comp]
  exact N.reindex_id _

theorem toSingle_slot (x : Space F u r {0}) : toSingle r (toSlot r x) = x := by
  rw [toSlot,toSingle,N.reindex_comp]
  exact N.reindex_id _

def originEquiv (F : Frame κ) (u r : ℝ) : Space F u r {0} ≃ₗᵢ[ℝ] Mass F u where
  toFun := toSlot r
  invFun := toSingle r
  left_inv := toSingle_slot
  right_inv := toSlot_single
  map_add' := map_add _
  map_smul' := map_smul _
  norm_map' x := by
    change ‖toSlot r x‖ = _
    refine le_antisymm (N.reindex_bound _ _ _) ?_
    conv_lhs => rw [← toSingle_slot x]
    exact N.reindex_bound _ _ _

theorem origin_point (η : Wide) (x : Fiber F u r {0}) :
    originEquiv F u r (point η x) = Slot.point η (slot x) := by
  change toSlot r _ = _
  rw [toSlot,point,map_smul,N.reindex_dirac]
  rfl


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support
end

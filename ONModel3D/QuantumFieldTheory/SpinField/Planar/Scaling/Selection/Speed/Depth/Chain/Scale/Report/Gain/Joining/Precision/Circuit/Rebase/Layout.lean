module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior.Physical

/-! One spatial rescaling for the complete layer, retained support and every independently selected component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Rebase

open Network Network.Flow Finset Acceleration Calibration
open Slot (Mass Room)
open Letter.Period.Magnetic
open Initial.Place (Valid Invariant act)
open Initial (Tested)
open Placement (shift center_shift last_shift hole_shift)
open Mark.Tree (nodes mem_nodes nodes_join)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Layout)
open Symmetry.Cube (Away Cover probe)
open Exterior (Reading Separation)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v w r s γ : ℝ} {η : Wide} {o : F.Tables}
    {X Y Z : Finset Site} {O : Family}

set_option maxHeartbeats 900000
open Register (lattice Packet)
open Translation.Packet (packets mem_packets)
open Translation.Vacuum (distant)
open Parent (Length Entries)
open Cluster (Scheme)
variable {H δ : ℝ} {m n : ℕ} {A : Type} [Fintype A]
    {D : Finset (Finset Site)} {U B : Finset Site}
    (g : Scheme F u r H δ m n) (l : Length F u r δ)

local notation "v₀" => r*(1/2+δ)
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Register (fine width_real)
open Report (tile)
open Raise (Covered)
open Turn
open Draw (Marked output)
variable (η : Wide) {p : Marked} {V : Finset (Finset Site)}

def Inside (m : ℕ) (r δ : ℝ) (X Y : Finset Site) :=
  ∀ x ∈ X, ∃ y ∈ Y,
    ‖fine m r x - r • embed y‖ + (width m:ℝ)⁻¹*(r*(1/2+δ)) ≤ r*(1/2+δ)

include g in
theorem covered (h : Covered m Y X) : Inside m r δ X Y := by
  have hp : Packet H ∅ := ⟨by simp,by simp⟩
  exact fun _ hx => Raise.covers g hp (by simp [Register.output]) h (mem_union_right _ hx)

include g in
theorem full (h : ∀ x ∈ X, Block.index 0 m x ∈ Y) : Inside m r δ X Y :=
  covered g (fun x hx => ⟨_,h x hx,Block.index_mem _ _ _⟩)

include g in
theorem fits (hy : Fits m u r δ Y V) (hb : Covered m Y B) :
    Inside m r δ (Register.support V ∪ B) Y := by
  intro x hx
  rcases mem_union.mp hx with h|h
  · obtain ⟨y,hY,he⟩ := hy x h
    exact ⟨y,hY,(add_le_add le_rfl (mul_le_mul_of_nonneg_left g.room
      (inv_pos.mpr (width_real m)).le)).trans he⟩
  exact covered g hb x h

variable (hx : Inside m r δ X Y)

def layout : Layout F (v₀) (v₀) r r (fun _ : Fin 1 => X) Y where
  scale _ := ⟨(width m:ℝ)⁻¹,inv_pos.mpr (width_real m)⟩
  center _ := 0
  small _ := inv_le_one_of_one_le₀ (by
    exact_mod_cast (show 1 ≤ width m from Block.width_pos m))
  period _ := g.period
  inside _ x h := by
    rw [add_zero]
    exact hx x h
  apart i j hij := (hij (Subsingleton.elim _ _)).elim

def rise : Space F (v₀) r X →L[ℝ] Space F (v₀) r Y :=
  ((layout g hx).product η g.protect (g.room.trans_lt g.small)).toContinuousLinearMap 0 0

theorem realign (z : Space F (v₀) r X) :
    rise g η hx z =
      (layout g hx).product η g.protect (g.room.trans_lt g.small) (fun _ => z) := by
  rw [rise,ContinuousMultilinearMap.toContinuousLinearMap_apply]
  congr 1
  funext i
  rw [Subsingleton.elim i 0,Function.update_self]

theorem rises (z : Fiber F (v₀) r X) :
    rise g η hx (Support.point η z) =
      Support.point η ((layout g hx).assemble (fun _ => z)) := by
  rw [realign,Layout.product_point]

theorem geometry (z : Fiber F (v₀) r X) :
    ((layout g hx).assemble (fun _ => z)).val = Placement.place 0 (tile F m 0) z.val := by
  let L := layout g hx
  have he : L.scale 0 = tile F m 0 := Subtype.ext (Report.tile_zero (F := F)).symm
  change Placement.stack (L.family (fun _ => z)) = _
  rw [Support.stack_one,Layout.family,he,show L.center 0 = 0 from rfl]

theorem same (hy : Fits m u r δ Y V) (hb : Covered m Y B) :
    rise g η (fits g hy hb) = squeeze g η hy hb := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Rebase
end

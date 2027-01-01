module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Local.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Trace.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Array.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Mass

/-! The complete uncompressed input for one parent uses all sites in
the enlarged active cube, including sites not seen by the original
kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Physical

open Network Network.Flow Finset Function
open Slot (Mass Room point)
open Letter.Period.Magnetic
open Report (Grading tile mesh_pos center center_gap zone site site_mem vacuum)
open Packing (Grid gap nearest nearest_le grid_lower)
open Initial.Place (act stack_mem)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Mark.Tree (nodes)
open scoped Classical

variable {κ : Type} {F : Frame κ} {m : ℕ} {u γ t : ℝ} {η : Wide}

structure Block (F : Frame κ) (m : ℕ) (u t : ℝ) where
  grading : Grading F m
  pos : 0 ≤ u
  small : u < 1/2
  edge : t + (tile F m 0).val*u ≤ u

namespace Block

variable (b : Block F m u t)

def layout : Placement.Layout F u u (zone m t).card where
  center i := Report.center (site (zone m t) i)
  scale _ := tile F m 0
  small _ := by rw [Report.tile_zero]; exact b.grading.fine.trans b.grading.small
  period _ := b.grading.tuned _
  inside i := (add_le_add (mem_filter.mp (site_mem (zone m t) i)).2 le_rfl).trans b.edge
  apart i j hij := by
    rw [center_gap,Report.tile_zero,← mul_add]
    have he := (grid_lower (zone m t) (site (zone m t) i)).trans
      (nearest_le _ _ _ (site_mem (zone m t) j) ((Report.site_inj _).ne hij.symm))
    exact (mul_le_of_le_one_right (inv_pos.mpr (mesh_pos m)).le
      (by linarith only [b.small])).trans he

local notation "E" => Mass F u
local notation "W" => Slot.Local F u
local notation "I" => { i // i ∈ zone m t }

def build (η : Wide) (hA : 1 ≤ F.protect) : ContinuousMultilinearMap ℝ (fun _ : I => E) E :=
  ContinuousMultilinearMap.domDomCongr (zone m t).equivFin.symm
    (b.layout.product η hA b.small)

def test (η : Wide) (hA : 1 ≤ F.protect) (L : E →L[ℝ] ℝ) :=
  L.compContinuousMultilinearMap (b.build η hA)

def placed (x : I → W) := b.layout.assemble (x ∘ (zone m t).equivFin.symm)

theorem point_build (η : Wide) (hA : 1 ≤ F.protect) (x : I → W) :
    b.build η hA (fun i => point η (x i)) = point η (b.placed x) :=
  b.layout.product_point η hA b.small (x ∘ (zone m t).equivFin.symm)

theorem nodes_placed (x : I → W) (z : Item) : z ∈ nodes (b.placed x).val ↔
    ∃ i : I, z ∈ (nodes (x i).val).image (act (Report.center i.val,tile F m 0)) := by
  change z ∈ nodes (Placement.stack _) ↔ _
  rw [stack_mem]
  have he (i : I) (w : Family) : nodes (Placement.place (Report.center i.val) (tile F m 0) w) =
      (nodes w).image (act (Report.center i.val,tile F m 0)) :=
    Initial.Place.nodes (Report.center i.val,tile F m 0) w
  change (∃ i : Fin (zone m t).card, z ∈ nodes (Placement.place
    (Report.center ((zone m t).equivFin.symm i).val) (tile F m 0)
      (x ((zone m t).equivFin.symm i)).val)) ↔ _
  simp only [he]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨(zone m t).equivFin.symm i,hi⟩
  rintro ⟨i,hi⟩
  exact ⟨(zone m t).equivFin i,by simpa only [Equiv.symm_apply_apply] using hi⟩

theorem tested (hA : 1 ≤ F.protect) {L : E →L[ℝ] ℝ} (hL : Initial.Tested L) :
    Array.Tested Initial.Tested (b.test η hA L) := by
  obtain ⟨T,hT⟩ := hL
  intro V i
  let e := (zone m t).equivFin
  have he (x : E) : update V i x ∘ e.symm = update (V ∘ e.symm) (e i) x := by
    have h := Array.aligned e.symm.injective V (e i) x
    rwa [Equiv.symm_apply_apply] at h
  change Initial.Tested (fun x => L (b.layout.product η hA b.small (update V i x ∘ e.symm)))
  simp_rw [he,hT]
  exact Initial.product_tested _ _ _ _ _ _ _

end Block
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Physical
end

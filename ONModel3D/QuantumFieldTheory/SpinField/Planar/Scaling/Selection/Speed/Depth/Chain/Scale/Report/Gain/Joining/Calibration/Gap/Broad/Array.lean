module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Buffer

/-! The complete uncompressed input for one parent uses all sites in
the enlarged active cube, including sites not seen by the original
kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad

open Network Network.Flow Finset Function
open Slot (Mass Room point)
open Letter.Period.Magnetic
open Report (Grading tile mesh_pos center center_gap zone site site_mem vacuum)
open Packing (Grid gap nearest nearest_le grid_lower)
open Initial.Place (act stack_mem)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Mark.Tree (nodes)
open Physical (Block)
open scoped Classical

variable {κ : Type} {F : Frame κ} {m : ℕ} {u γ t : ℝ} {η : Wide}

namespace Buffer

variable {v : ℝ} (p : Buffer F m u v t) (a : Grid m)

local notation "E" => Mass F u
local notation "W" => Slot.Local F u
local notation "I" => { i // i ∈ zone m t }

def build (η : Wide) (hA : 1 ≤ F.protect) : ContinuousMultilinearMap ℝ (fun _ : I => E) E :=
  ContinuousMultilinearMap.domDomCongr (zone m t).equivFin.symm
    ((p.layout a).product η hA p.b.small)

def test (η : Wide) (hA : 1 ≤ F.protect) (L : E →L[ℝ] ℝ) :=
  L.compContinuousMultilinearMap (p.build a η hA)

def placed (x : I → W) := (p.layout a).assemble (x ∘ (zone m t).equivFin.symm)

def allowed {v : ℝ} (a : Grid m) (x : I → W) := ∀ i : I, Slot.ValidLocal F (room (v := v) (u := u) a i.val) (x i).val

theorem allowed_iff (x : I → W) :
    (p.layout a).allowed (x ∘ (zone m t).equivFin.symm) ↔ allowed (v := v) a x := by
  change (∀ i : Fin (zone m t).card, Slot.ValidLocal F
    (room (v := v) (u := u) a ((zone m t).equivFin.symm i).val) (x ((zone m t).equivFin.symm i)).val) ↔ _
  refine ⟨fun h i => ?_,fun h i => h _⟩
  simpa only [Equiv.symm_apply_apply] using h ((zone m t).equivFin i)

theorem point_build (η : Wide) (hA : 1 ≤ F.protect) (x : I → W) :
    p.build a η hA (fun i => point η (x i)) =
      if allowed (v := v) a x then point η (p.placed a x) else 0 := by
  change (p.layout a).product η hA p.b.small (fun i => point η ((x ∘ (zone m t).equivFin.symm) i)) = _
  rw [Layout.product_point,allowed_iff]
  rfl

theorem nodes_placed (x : I → W) (hx : allowed (v := v) a x) (z : Item) :
    z ∈ nodes (p.placed a x).val ↔
    ∃ i : I, z ∈ (nodes (x i).val).image (act (Report.center i.val,size a i.val (F := F))) := by
  rw [placed,Layout.assembled _ _ ((p.allowed_iff a x).mpr hx)]
  rw [stack_mem]
  have he (i : I) (w : Family) : nodes (Placement.place (Report.center i.val) (size (F := F) a i.val) w) =
      (nodes w).image (act (Report.center i.val,size (F := F) a i.val)) :=
    Initial.Place.nodes (Report.center i.val,size (F := F) a i.val) w
  change (∃ i : Fin (zone m t).card, z ∈ nodes (Placement.place
    (Report.center ((zone m t).equivFin.symm i).val) (size (F := F) a ((zone m t).equivFin.symm i).val)
      (x ((zone m t).equivFin.symm i)).val)) ↔ _
  simp only [he]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨(zone m t).equivFin.symm i,hi⟩
  rintro ⟨i,hi⟩
  exact ⟨(zone m t).equivFin i,by simpa only [Equiv.symm_apply_apply] using hi⟩

theorem tested (hA : 1 ≤ F.protect) {L : E →L[ℝ] ℝ} (hL : Initial.Tested L) :
    Array.Tested Initial.Tested (p.test a η hA L) := by
  obtain ⟨T,hT⟩ := hL
  intro V i
  let e := (zone m t).equivFin
  have he (x : E) : update V i x ∘ e.symm = update (V ∘ e.symm) (e i) x := by
    have h := Array.aligned e.symm.injective V (e i) x
    rwa [Equiv.symm_apply_apply] at h
  change Initial.Tested (fun x => L ((p.layout a).product η hA p.b.small (update V i x ∘ e.symm)))
  simp_rw [he,hT]
  exact (p.layout a).tested η hA p.b.small _ _ T

end Buffer
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad
end

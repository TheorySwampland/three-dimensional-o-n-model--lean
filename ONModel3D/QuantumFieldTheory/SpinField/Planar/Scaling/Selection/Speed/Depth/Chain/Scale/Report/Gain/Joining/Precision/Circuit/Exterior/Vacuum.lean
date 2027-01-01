module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Attach

/-! The full ordinary complement has empty node set after summing its labels. Keep the exact measure used in the original packet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior

open Network Network.Flow Finset Acceleration Calibration
open Slot (Room Mass scale)
open Letter.Period.Magnetic
open Initial.Place (Valid Invariant act)
open Initial (Tested)
open Placement (shift center_shift last_shift hole_shift)
open Mark.Tree (nodes mem_nodes nodes_join)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Layout)
open Symmetry.Cube (Away Cover probe)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r s γ : ℝ} {η : Wide} {o : F.Tables}
    {X Y : Finset Site} {O : Family}
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Register (Packet Isolated fine width_real position source zoom anchor)
open Turn
open Cluster (Scheme site)
open Initial.Window (shrink reduced)

variable {H δ q : ℝ} {a m k : ℕ} {D : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (h : Room F u η γ)
    {w : Draw.Mark D} (hc : Draw.Cluster m H w)

local notation "v₀" => r*(1/2+δ)
open Report (vacuum tile)
open Raise (occupied mix attach Covered)
variable {B : Finset Site} (ht : 1/2+δ+u ≤ 1) (hd : Disjoint (Register.support D) B)
    (hr : r ≤ 1) (hp : ∃ p : ℤ, r = F.period^p)
    (hy : Fits m u r δ Y D) (hb : Covered m Y B)

def vacant (B : Finset Site) :=
  (Raise.ordinary g hr hp B).assemble
    (fun _ => Support.single r (Initial.Place.blank F u))

theorem vacant_nodes (B : Finset Site) : nodes (vacant g hr hp B).val = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨i,hi⟩ := (Turn.assembled _ _ _).mp hz
  obtain ⟨b,hb,_⟩ := mem_image.mp hi
  obtain ⟨j,_⟩ := mem_nodes.mp hb
  exact Fin.elim0 j

theorem vacant_total {A : Type} [Fintype A] (U : A → Mass F u) (B : Finset Site)
    (hu : ∑ a, U a = vacuum F u η) :
    ∑ x, Raise.idle g η hr hp U B x = Support.point η (vacant g hr hp B) := by
  rw [Raise.idle_total,hu,Report.vacuum,Turn.single_point]
  exact (Raise.ordinary g hr hp B).product_point η g.protect g.small
    (fun _ => Support.single r (Initial.Place.blank F u))

def fill (η : Wide) : Space F (v₀) r (Register.support D) →L[ℝ] Space F (v₀) r Y :=
  (squeeze g η hy hb).comp ((attach g η ht hd).comp
    (N.product.flip (Support.point η (vacant g hr hp B))))

theorem tested_fill {T : Space F (v₀) r Y →L[ℝ] ℝ} (hT : Tested T) (η : Wide) :
    Tested (T.comp (fill g ht hd hr hp hy hb η)) := by
  have h₁ : Tested (T.comp (squeeze g η hy hb)) := Turn.tested_slot _ _ _ _ hT _ _
  exact Parent.tested_left (Parent.tested_attach g η ht hd h₁)
    (Support.point η (vacant g hr hp B))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior
end

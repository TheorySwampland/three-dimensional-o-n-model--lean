module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Chart

/-! The complete original cylinder is separately tested in the same microscopic slots as the ordered activation product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin

open Finset Network Network.Flow Acceleration Calibration
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Support (Space Fiber)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed
open Direct.Stack (Same Symmetric)
open Mark.Tree (nodes nodes_join)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u v w r : ℝ} {X Y Z : Finset Site} {η : Wide}

open Precision.Circuit.Action (Uses)
open Precision.Circuit
open Scaling.Selection.Letter.Period.Magnetic
open Initial.Place (act)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {a : Space F u r X} {b : Space F v r Y}
    {p q : Site → Space F (r/2) r {0}}
set_option maxHeartbeats 950000

open Joining.Precision
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Full (empty_join)
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed (slot_nodes frameAt act_compose)
open Initial.Place (compose Invariant)
open Joining.Precision.Visit (dilation dilation_mul)

variable {M L ℓ : ℕ} {o : F.Tables}
    {hA : 1 ≤ F.protect} {hs : (Slot.scale F ℓ).val/2 < 1/2}
    {O : ContinuousMultilinearMap ℝ (fun _ : ↥(box M) =>
      Space F ((Slot.scale F ℓ).val/2) (Slot.scale F ℓ).val {0}) ℝ}

local notation "r₀" => Subtype.val (Slot.scale F ℓ)

def chart (L : Placement.Layout F u v X.card) (η : Wide)
    (hA : 1 ≤ F.protect) (hu : u < 1/2) (x : Site → Space F u r {0}) :=
  L.product η hA hu (fun i => Support.toSlot r (x (X.equivFin.symm i).val))

theorem chart_uses (L : Placement.Layout F u v X.card) (η : Wide)
    (hA : 1 ≤ F.protect) (hu : u < 1/2) (r : ℝ) :
    Uses (P := fun _ : Site => Fiber F u r {0}) X (chart (X := X) (r := r) L η hA hu) := by
  let e := fun i => (X.equivFin.symm i).val
  have hi : Function.Injective e := Subtype.val_injective.comp X.equivFin.symm.injective
  have he : univ.image e = X := by
    ext i
    rw [mem_image]
    constructor
    · rintro ⟨k,_,rfl⟩
      exact (X.equivFin.symm k).property
    intro h
    exact ⟨X.equivFin ⟨i,h⟩,mem_univ _,by simp [e]⟩
  have ht (T : Slot.Mass F v →L[ℝ] ℝ) (hT : Tested T) (x : Fin X.card → Slot.Mass F u)
      (i : Fin X.card) : Tested (T.comp ((L.product η hA hu).toContinuousLinearMap x i)) := by
    obtain ⟨R,hR⟩ := hT
    obtain ⟨U,hU⟩ := Initial.product_tested L η hA hu x i R
    exact ⟨U,fun y => (hR _).trans (hU y)⟩
  have hu' := Action.singleton (P := fun _ : Site => Fiber F u r {0}) e hi
    (E := fun _ => Slot.Local F u) (p := fun i x => Support.toSlot r (x (e i)))
    (fun i => (Uses.slot (P := fun _ : Site => Fiber F u r {0}) (e i)).move
      (Support.toSlot r) fun _ => Turn.tested_reindex _ _)
    (L.product η hA hu) ht
  rw [he] at hu'
  exact hu'

theorem chart_point (L : Placement.Layout F u v X.card) (η : Wide)
    (hA : 1 ≤ F.protect) (hu : u < 1/2) (x : Site → Fiber F u r {0}) :
    chart (X := X) L η hA hu (fun i => Support.point η (x i)) =
      Slot.point η (L.assemble (fun i => Support.slot (x (X.equivFin.symm i).val))) := by
  have hh (i) : Support.toSlot r (Support.point η (x i)) = Slot.point η (Support.slot (x i)) :=
    Support.origin_point η _
  simp only [chart,hh,Placement.Layout.product_point]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end

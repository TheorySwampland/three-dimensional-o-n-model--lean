module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Section
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Vacant

/-! The unused positions contribute one genuine vacuum graph. It has no nodes and keeps the placement of every retained graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask

open Finset Network Network.Flow Acceleration
open Scaling.Selection.Letter.Period.Magnetic
open Support (Space Fiber)
open Precision.Circuit
open Mark.Tree (nodes nodes_join)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {θ : Wide} {o : F.Tables}
    {r u : ℝ} {X V : Finset Site}

def blank (F : Frame κ) (θ : Wide) (r : ℝ) :=
  Support.point θ (Support.unit F (r/2) r {0})

set_option maxHeartbeats 1200000 in
theorem vacancy (hr : 0 < r) (hA : 1 ≤ F.protect) (hs : r/2 < 1/2)
    (p : Site → Space F (r/2) r {0}) (h : ∀ i ∈ X, p i = blank F θ r) :
    ∃ y : Fiber F (r/2) r X, nodes y.val = ∅ ∧ Arranged θ p (Support.point θ y) := by
  obtain ⟨f,hf,_,he⟩ := Arranged.layout θ p X.equivFin.symm hr le_rfl hA hs
  let x := fun _ : Site => Support.unit F (r/2) r {0}
  obtain ⟨y,hy,hn⟩ := he x
  refine ⟨y,?_,f,hf,(hf.only p _ h).trans hy,he⟩
  rw [hn]
  refine eq_empty_iff_forall_notMem.mpr fun z hz => ?_
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hz
  change z ∈ nodes (Placement.translate
    (r • Stress.Fixed.Construction.Mesh.Root.embed i) (x i).val) at hi
  rw [Turn.translated,node_unit,image_empty] at hi
  exact notMem_empty _ hi

set_option maxHeartbeats 1250000 in
theorem attach {p : Site → Space F (r/2) r {0}} {T : Table.Map (Fiber F u r X)}
    {Z : Table.Map (Fiber F u r V)}
    (hr : 0 < r) (hu : r/2 ≤ u) (hx : X ⊆ V)
    (hi : Initial.Place.Invariant F (Flow.value F.cost F.period_pos o θ.width))
    (ht : Exterior.Reading θ o Placement.empty ((N.eval _).flip T))
    (hz : Exterior.Reading θ o Placement.empty ((N.eval _).flip Z))
    {a : Space F u r X} {b : Space F (r/2) r X}
    (ha : Arranged θ p a) (hb : Arranged θ p b)
    (y : Fiber F (r/2) r (V \ X)) (hy : nodes y.val = ∅) :
    N.eval _ a T = N.eval _ ((room hr hu hx).glue θ b (Support.point θ y)) Z := by
  obtain ⟨f,hf,rfl,hf'⟩ := ha
  obtain ⟨g,hg,rfl,hg'⟩ := hb
  let d := room hr hu hx
  refine Action.read (P := fun _ : Site => Fiber F (r/2) r {0})
    (fun _ => Support.unit F (r/2) r {0}) (fun _ => Support.point θ)
    (fun _ _ _ => Calibration.Parent.on_points θ) hf hg ht.tested
    (tested_left d θ hz.tested (Support.point θ y)) ?_ p
  intro x
  obtain ⟨i,hi',hj⟩ := hf' x
  obtain ⟨j,hj',hk⟩ := hg' x
  rw [hi',hj',left_apply,d.point]
  refine agree hi ht hz _ _ ?_
  change nodes i.val = nodes (Flow.join j.val y.val)
  rw [nodes_join,hy,union_empty,hj,hk]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask
end

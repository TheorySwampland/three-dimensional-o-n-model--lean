module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Opening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Nodes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Point.Composition

/-! Evaluate a single input in its own frame by recentering the exterior test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q v s b : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a c : Spacing}


open UniqueCFT.Rigidity.Arc (Jet)
open Mark (undo)
open Mark.Book (Remote)
open Initial.Place (act)
open Flow.Slot (point)
open Placement (place)
open QFTInfra.Foundation (radius)
open Full (Chart testAt rows normal_test points)

variable {η : Wide} {P : Probes n F q} {Q : Probes n F u}
    {R : Family → Jet ℂ n} {O : Family}
    (L : Layout F q u 1)

def recenter (O : Family) :=
  place (undo (frameAt L 0)).1 (undo (frameAt L 0)).2 O

theorem recenter_nodes (O : Family) (w : Flow.Slot.Local F q) :
    (Mark.Tree.nodes (join (recenter L O) w.val)).image (act (frameAt L 0)) =
      Mark.Tree.nodes (join O (L.assemble (fun _ => w)).val) := by
  rw [Mark.Tree.nodes_join,Finset.image_union,Mark.Tree.nodes_join,recenter,
    Initial.Place.restore]
  refine congrArg (Mark.Tree.nodes O ∪ ·) ?_
  change _ = Mark.Tree.nodes (Placement.stack _)
  rw [Local.Point.stack_one]
  exact (Initial.Place.nodes (frameAt L 0) w.val).symm

variable (p : Chart η P R) (g : Chart η Q R) (hr : Initial.Place.Invariant F R)
    (hf : Fit F) (hq : q < 1/2) (hv : ∀ w : Flow.Slot.Local F q,
      Initial.Place.Valid F (join O (L.assemble (fun _ => w)).val))
    (ho : Remote F (recenter L O))

include p g hr hf hq hv ho in
theorem recenter_mass (M : Mass F q) :
    testAt (Q O) (L.product η hf.one hq (fun _ => M)) =
      testAt (P (recenter L O)) M := by
  let y : Fin 1 → Mass F q := fun _ => 0
  have he (X : Mass F q) : Function.update y 0 X = fun _ => X := by
    funext j
    rw [Subsingleton.elim j 0,Function.update_self]
  have hx := (rows g O L hf.one hq y 0).ext
    (normal_test (p.normal (recenter L O))) (points F q η)
  refine Eq.trans ?_ (congrFun (hx ?_) M)
  · rw [Function.comp_apply,he]
  intro w
  rw [Function.comp_apply,he,L.product_point η hf.one hq (fun _ => w),g.point_eq,p.point_eq]
  exact (hr _ _ _ ⟨ho.join hf hq w.property,Flow.Slot.tuned_join F ho.tuned w.property.2.1⟩
    (hv w) (recenter_nodes L O w)).symm

include p g hr hf hq hv ho in
theorem recenter_jet (V : Values n (Mass F q)) :
    pair (Q O) (fun i => L.product η hf.one hq (fun _ => V i)) =
      pair (P (recenter L O)) V := by
  rw [Full.pair_sum,Full.pair_sum]
  exact Finset.sum_congr rfl fun i _ => congrArg (· * basis n i)
    (recenter_mass L p g hr hf hq hv ho (V i))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Intrinsic.Distant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Component.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Side

/-! All roots of the common cap have the same unnumbered complements. The volume term uses the very same opposite integration domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Intrinsic

open Network Network.Flow Finset MeasureTheory
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Network.Flow.Room (Proper Buffered Ample)
open Acceleration.Start
open Acceleration.Start.Transfer (Values)
open Diamond (Gate Branch Adjacent)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {w z : Flow.Family} {i j : Item} {n m : ℕ}
    {W : Values}
open QFTInfra.Foundation (Point)
open Room (Avoids)
variable [MeasurableSpace κ] {d : ℕ} {o : F.Tables} {M : Motor F T d o}
set_option maxHeartbeats 950000
open Motor (word capped tip opposite measurable_capped measurableSet_opposite)
open Room (Pane)
variable {k : Bool}

namespace Material

variable (H : Material M W) (hw : Pane F k w q) (hz : Pane F k z q)
    (he : nodes w = nodes z)

include he

omit [MeasurableSpace κ] in
theorem cap_nodes (F : Frame κ) (k : Bool) (b : Fin F.ends.count) (q : Flow.Sphere) :
    nodes (capped F k b (w,q)) = nodes (capped F k b (z,q)) := by
  simp only [capped,nodes_join,he]

include H hw hz

theorem volume (b : Fin F.ends.count) (p : Fin d) :
    let X := F.denseAt M.density M.density_weight T.fine (capped F k b) (measurable_capped k b)
      (opposite F T k b) (measurableSet_opposite k b) (fun _ => 1) measurable_const
      (fun _ => one_pos) F.hulled
    X.form W ((w,q),p) = X.form W ((z,q),p) := by
  by_cases h₀ : w.1 = 0
  · rw [unpopulated he h₀]
  have h₁ : (capped F k b (w,q)).1 ≠ 0 :=
    Nat.ne_of_gt ((Nat.pos_of_ne_zero h₀).trans_le (Nat.le_add_right ..))
  exact H.dense (capped F k b) (measurable_capped k b)
    (opposite F T k b) (measurableSet_opposite k b) (fun t : Hulled => pad t.1 t.2)
    measurable_pad p (cap_nodes he F k b q) h₁ (H.ample.opposite_region H.fit H.placement hw b)
    (H.ample.opposite_region H.fit H.placement hz b) (fun _ => Iff.rfl)
    (fun _ hy => hw.avoids H.ample.margins H.fit hy)

variable [Fintype κ] [DiscreteMeasurableSpace κ]

theorem endpoint (b : Fin F.ends.count) (p : Fin d) (a : Fin (word F k b).size) :
    M.touch.form W (Flow.root (capped F k b (w,q)) (tip F k b a (w,q)),p) =
    M.touch.form W (Flow.root (capped F k b (z,q)) (tip F k b a (z,q)),p) := by
  let i := tip F k b a (w,q)
  have hh : nodes (sift Differs i (capped F k b (w,q))) =
      nodes (sift Differs i (capped F k b (z,q))) := by
    rw [sift_nodes,sift_nodes,cap_nodes he]
  exact H.touch (hw.root H.fit H.placement b a) (hz.root H.fit H.placement b a)
    hh i.color p

end Material

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Intrinsic
end

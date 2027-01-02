module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Intrinsic.Pane

/-! The complete intrinsic side of a seam is invariant under any enumeration of its proper inner diagram. -/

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

variable (H : Material M W) (hw : Pane F true w q) (hz : Pane F true z q)
    (he : nodes w = nodes z)

open Flow.Joint.Density (shut)
open Room (same_weight)
include H hw hz he

variable [Fintype κ] [DiscreteMeasurableSpace κ]

theorem contribution (b : Fin F.ends.count) (p : Fin d)
    (i : Option (Option (Option (Fin (word F true b).size)))) :
    (M.sideTerm true b i).form W ((w,q),p) = (M.sideTerm true b i).form W ((z,q),p) := by
  have hh (v : Flow.Family) : (Motor.shut o true b).form W (v,q) =
      W (capped F true b (v,q)) :=
    shut H.ample H.fit true b (v,q) o W
  rcases i with _ | _ | _ | j
  · rw [Motor.sideTerm]
    refine scale ?_ ?_ rfl (H.volume hw hz he b p)
    · change |(1:ℝ)| * ((F.hulledRow d).amp ((w,q),p) * 1) * _ ≤ _
      rw [mul_one]
      exact same_weight (F.hulledRow d) (m := fun _ => 1) (p := ((w,q),p))
        (abs_one.trans_le H.ample.bounds.one)
    change |(1:ℝ)| * ((F.hulledRow d).amp ((z,q),p) * 1) * _ ≤ _
    rw [mul_one]
    exact same_weight (F.hulledRow d) (m := fun _ => 1) (p := ((z,q),p))
      (abs_one.trans_le H.ample.bounds.one)
  · rw [Motor.sideTerm]
    refine scale ?_ ?_ rfl ?_
    · exact same_weight (F.hulledRow d) (m := fun _ => -((word F true b).size:ℝ))
        (p := ((w,q),p)) (H.ample.word_price true b)
    · exact same_weight (F.hulledRow d) (m := fun _ => -((word F true b).size:ℝ))
        (p := ((z,q),p)) (H.ample.word_price true b)
    exact congrArg (· * M.drift.form W p) ((hh w).trans ((H.identical _ _
      (hw.close H.fit H.placement b) (hz.close H.fit H.placement b)
        (cap_nodes he F true b q)).trans (hh z).symm))
  · rw [Motor.sideTerm]
    refine scale ?_ ?_ rfl ?_
    · exact H.ample.hull_price H.fit true b w q
    · exact H.ample.hull_price H.fit true b z q
    exact H.away (hw.enclose H.ample.margins H.fit H.placement b)
      (hz.enclose H.ample.margins H.fit H.placement b) (cap_nodes he F true b q) p
  rw [Motor.sideTerm]
  refine scale ?_ ?_ rfl (H.endpoint hw hz he b p j)
  · exact H.ample.tip_price H.fit H.placement hw b j
  exact H.ample.tip_price H.fit H.placement hz b j

theorem side (b : Fin F.ends.count) (p : Fin d) :
    (M.side true b).form W ((w,q),p) = (M.side true b).form W ((z,q),p) := by
  change (∑ i, (M.sideTerm true b i).form W ((w,q),p)) =
    ∑ i, (M.sideTerm true b i).form W ((z,q),p)
  exact sum_congr rfl fun i _ => H.contribution hw hz he b p i

omit hw hz he in
theorem same {a b : Hulled} (ha : Pane F true a.1 a.2) (hb : Pane F true b.1 b.2)
    (hn : nodes a.1 = nodes b.1) (hq : a.2 = b.2) (i : Fin F.ends.count) (p : Fin d) :
    (M.side true i).form W (a,p) = (M.side true i).form W (b,p) := by
  rw [← hq] at hb
  exact (H.side ha hb hn i p).trans
    (congrArg (fun q => (M.side true i).form W ((b.1,q),p)) hq)

end Material

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Intrinsic
end

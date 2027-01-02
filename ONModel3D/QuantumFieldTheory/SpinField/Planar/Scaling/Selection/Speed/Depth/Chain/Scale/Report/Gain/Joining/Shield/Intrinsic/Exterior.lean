module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Intrinsic.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Intrinsic.Crown
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Distant

/-! The actual exterior volume correction indexed by the number of enclosing shells. -/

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

open Flow.Joint.Density (paid)
open Room (Enclosure)

namespace Material

variable (H : Material M W) (hw : Enclosure F w q) (hz : Enclosure F z q)
    (he : nodes w = nodes z)
include H hw hz he

open Flow.Frame (wrap measurable_wrap shellsOnly measurable_shellsOnly)

theorem wrapped (p : Fin d) :
    let X := F.exterior T M.density M.density_weight (F.flat o) rfl
      wrap measurable_wrap Prod.snd measurable_snd 0 F.hulled
    X.form W ((w,q),p) = X.form W ((z,q),p) := by
  by_cases h₀ : w.1 = 0
  · rw [unpopulated he h₀]
  intro X
  unfold X Frame.exterior
  refine tally ?_ ?_ fun n => ?_
  · intro n
    change |F.puff n| * (F.diagram.amp (pad (wrap ((w,q),n)) q) * 1) * _ ≤ _
    rw [mul_one]
    exact H.ample.wrap_price H.fit w q n
  · intro n
    change |F.puff n| * (F.diagram.amp (pad (wrap ((z,q),n)) q) * 1) * _ ≤ _
    rw [mul_one]
    exact H.ample.wrap_price H.fit z q n
  have hn : nodes (wrap ((w,q),n)) = nodes (wrap ((z,q),n)) := by
    simp only [wrap,nodes_join,he]
  have h₁ : (wrap ((w,q),n)).1 ≠ 0 := by
    change w.1 + (ring q n).1 ≠ 0
    exact Nat.ne_of_gt ((Nat.pos_of_ne_zero h₀).trans_le (Nat.le_add_right ..))
  refine H.dense wrap measurable_wrap (F.beyond T Prod.snd 0)
    (F.measurableSet_beyond T measurable_snd 0)
    (fun t => pad (wrap t) t.1.2)
    (measurable_pad.comp (measurable_wrap.prodMk (measurable_snd.comp measurable_fst)))
    p hn h₁ (H.ample.wrap_region H.fit H.placement hw n)
    (H.ample.wrap_region H.fit H.placement hz n) (fun _ => Iff.rfl) ?_
  intro y hy
  exact (Room.beyond_zero hy).avoids H.ample.margins H.fit (hw.local_at H.fit n)

omit hw hz he in
theorem bare (w z : Flow.Family) (q : Flow.Sphere) (p : Fin d) :
    let X := F.exterior T M.density M.density_weight (F.flat o) rfl
      shellsOnly measurable_shellsOnly Prod.snd measurable_snd 0 Weight.one
    X.form W ((w,q),p) = X.form W ((z,q),p) := by
  intro X
  unfold X Frame.exterior
  refine tally ?_ ?_ (fun _ => rfl)
  · intro n
    change |F.puff n| * (F.diagram.amp (pad (ring q n) q) * 1) * _ ≤ _
    rw [mul_one]
    exact H.ample.shells_price H.fit q n
  intro n
  change |F.puff n| * (F.diagram.amp (pad (ring q n) q) * 1) * _ ≤ _
  rw [mul_one]
  exact H.ample.shells_price H.fit q n

end Material

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Intrinsic
end

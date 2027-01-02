module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Intrinsic.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Intrinsic.Tally
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Halo

/-! The shell endpoint and stem readings are unchanged under reordering the other items of a diagram. -/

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
open Room (ClearAt)
namespace Material

variable (H : Material M W) (hw : ClearAt F w q) (hz : ClearAt F z q)
    (he : nodes w = nodes z)
include H hw hz he

theorem husks (b : Fin 2) :
    (F.husks T M.zeroth M.zeroth_weight).form W (w,q,b) =
      (F.husks T M.zeroth M.zeroth_weight).form W (z,q,b) := by
  rw [Frame.husks]
  refine tally (H.ample.husk_price w q b) (H.ample.husk_price z q b) fun n => ?_
  refine H.identical _ _ (H.ample.margins.husk_proper H.fit hw b n)
    (H.ample.margins.husk_proper H.fit hz b n) ?_
  simp only [Frame.husk,nodes_join,he]

theorem stems (b : Fin 2) (i : Fin F.ends.count) :
    (F.stems T i M.first M.first_weight).form W (w,q,b) =
      (F.stems T i M.first M.first_weight).form W (z,q,b) := by
  rw [Frame.stems]
  refine tally (H.ample.stem_price H.fit w q b i) (H.ample.stem_price H.fit z q b i) fun n => ?_
  refine H.identical _ _ (H.ample.stem_proper H.fit H.placement hw b i n)
    (H.ample.stem_proper H.fit H.placement hz b i n) ?_
  simp only [Frame.stem,nodes_join,he]

theorem halo (b : Fin 2) (p : Fin d) :
    (F.halo T M.density M.density_weight M.zeroth M.zeroth_weight).form W ((w,q,b),p) =
    (F.halo T M.density M.density_weight M.zeroth M.zeroth_weight).form W ((z,q,b),p) := by
  rw [Frame.halo]
  refine tally ?_ ?_ fun n => ?_
  · intro n
    change |F.puff n| * (F.diagram.amp (F.husk T ((w,q,b),n)) * 1) * _ ≤ _
    rw [mul_one]
    exact H.ample.husk_price w q b n
  · intro n
    change |F.puff n| * (F.diagram.amp (F.husk T ((z,q,b),n)) * 1) * _ ≤ _
    rw [mul_one]
    exact H.ample.husk_price z q b n
  have hn : nodes (F.husk T ((w,q,b),n)) = nodes (F.husk T ((z,q,b),n)) := by
    simp only [Frame.husk,nodes_join,he]
  have hn₁ : (F.husk T ((w,q,b),n)).1 ≠ 0 := by
    exact Nat.succ_ne_zero _
  refine H.dense (F.husk T) (F.measurable_husk T) (F.shells T) (F.measurableSet_shells T)
    (F.husk T) (F.measurable_husk T) p hn hn₁
    (H.ample.halo H.fit H.placement hw b n) (H.ample.halo H.fit H.placement hz b n)
    (fun _ => Iff.rfl) ?_
  intro y hy
  rw [H.ample.margins.husk_eq]
  exact (H.ample.margins.contact H.fit hy).avoids H.fit hw n b

end Material

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Intrinsic
end

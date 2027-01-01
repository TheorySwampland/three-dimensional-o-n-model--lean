module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Display
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Empty
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Index

/-! At the true empty input, the only surviving unmarked bulk insertion is a connected difference. It vanishes pointwise when both readings are the same normalized physical law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc

open Network Network.Flow Network.Flow.Room Finset MeasureTheory Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Carrier Fiber unit)
open Acceleration.Start
open Acceleration.Start.Transfer (Values)
open Network.Volume (Space)
open scoped Classical Topology

variable {κ : Type} {F G : Frame κ} {T : Tuning κ}
    {η a θ : Wide} {r u c b : ℝ} {X : Finset Site}
    {E : Set (Flow.Family × Space)}

theorem clear_vacant (F : Frame κ) (q : Flow.Sphere) :
    F.touched (tag (Flow.vacant,q)) = 0 ∧ tag (Flow.vacant,q) ∉ F.blocked := by
  constructor
  · rw [Frame.touched,touching,sift_card]
    exact sum_eq_zero fun i _ => Fin.elim0 i
  intro h
  exact Nat.not_lt_zero _ (mark_index (blocked_at h).1)

theorem marks_vacant : markSet Flow.vacant = ∅ := by
  refine eq_empty_of_forall_notMem fun _ hm => ?_
  obtain ⟨i,_,_⟩ := mem_biUnion.mp hm
  exact Fin.elim0 i

theorem local_vacant (F : Frame κ) (T : Tuning κ)
    (W V : Values) (d : Transfer.Vector F) (A : Transfer.Dual F) (L : Table.Map ℕ)
    (q : Flow.Sphere) :
    Transfer.localValue F T W V d A L Flow.vacant q =
      Transfer.plain F W V d Flow.vacant q := by
  rw [Transfer.localValue,ite_eq_left (clear_vacant F q).1,
    Transfer.open_clear _ _ _ _ _ (clear_vacant F q).2]

theorem plain_vacant (F : Frame κ) {W : Values} (hw : W Flow.vacant = 1)
    (d : Transfer.Vector F) (q : Flow.Sphere) :
    Transfer.plain F W W d Flow.vacant q = 0 := by
  simp only [Transfer.plain,Transfer.connected,Network.Flow.Joint.Density.Annulus.vacant_join,hw,
    one_mul,sub_self,mul_zero,sum_const_zero,tsum_zero]

theorem bulk_vacant (F : Frame κ) (T : Tuning κ) (b r : ℝ)
    (E : Set (Flow.Family × Space)) {W : Values} (hw : W Flow.vacant = 1)
    (d : Transfer.Vector F) (A : Transfer.Dual F) (L : Table.Map ℕ) (y : Space) :
    Transfer.Bulk.display F T b r E W (fun _ => W) d A L Flow.vacant y = 0 := by
  rw [Transfer.Bulk.display,Set.indicator]
  split
  · rw [local_vacant,plain_vacant F hw,mul_zero]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc
end

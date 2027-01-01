module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Separate

/-! One marked packet sees equal inputs if its output lies inside the smaller region. Each possible choice of representative obeys this constraint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order

open Filter
open scoped Topology

open scoped NNReal ENNReal
open Finset Function

open Network Network.Flow
open Acceleration.Bundle (Activity Sheet Pair view)
open Support (Space)
open Register (Packet output)
open scoped Classical

variable {κ L : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {F : Frame κ} {u r H δ q ε : ℝ} {η : Wide}
    {m a N i j d : ℕ} {W W' : Set Site}
    {X Y : Finset Site} {D : Finset (Finset Site)}

set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 650000

open Cluster (Scheme entry cast_same)
variable (g : Scheme F u r H δ m a) {v w : Pair F u r}
    (hv : (v.1,w.1) ∈ graph F u r q (cone m N (i+1) j))
    (hw : (v.2,w.2) ∈ points (Slot.Mass F u) (cone m N (i+1) j))
    (hj : j < N/2) (h : Packet H D) (p : Turn.Draw.Mark D)
    (hy : ∀ y ∈ Turn.Draw.output m p, y ∈ cone m N i (j+1))
include g hv hw hj h hy

theorem packet_entry (hx : X ∈ D) :
    entry F u r q m H D X v = entry F u r q m H D X w := by
  have hn := (h.connected X hx).1
  have he := contains g.geometry hj h p hy X hx
  unfold Cluster.entry
  split
  · apply cast_same
    exact congrArg (Support.toSingle r) (hw _ (he _ (Register.anchor_mem hn)))
  apply cast_same
  exact hv X hn he

theorem packet_term (e : Turn.Draw.output m p = Y) (ed : D.card = d) (t : ℝ) :
    Turn.Draw.term g η h p q e ed (fun _ => (t,v)) =
      Turn.Draw.term g η h p q e ed (fun _ => (t,w)) := by
  subst Y d
  change Turn.Draw.merge g η h p q (fun _ => v) = Turn.Draw.merge g η h p q (fun _ => w)
  rw [Turn.Draw.merge_apply,Turn.Draw.merge_apply]
  exact congrArg (Bundle.extend F r g.room _)
    (congrArg ((Turn.Draw.placement g h p).product η g.protect g.small) (funext fun k =>
      packet_entry g hv hw hj h p hy (h.enumerate k).property))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order
end

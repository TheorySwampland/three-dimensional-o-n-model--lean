module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Motion

/-! Sum over marked representatives with their original weights. The resulting coefficient has the same finite region of dependence. -/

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

open Cluster (Scheme Paid)
variable (g : Scheme F u r H δ m a) (hp : Paid F η a m H ε q)
    {v w : Pair F u r}
    (hv : (v.1,w.1) ∈ graph F u r q (cone m N (i+1) j))
    (hw : (v.2,w.2) ∈ points (Slot.Mass F u) (cone m N (i+1) j))
    (hj : j < N/2)

include hv hw hj in
theorem layer_eq (hy : ∀ y ∈ Y, y ∈ cone m N i (j+1)) (t : ℝ) (d s : ℕ) :
    Turn.Draw.layer g η q Y d s (fun _ => (t,v)) = Turn.Draw.layer g η q Y d s (fun _ => (t,w)) := by
  rw [Turn.Draw.layer,_root_.sum_apply,_root_.sum_apply]
  refine sum_congr rfl fun p _ => ?_
  rw [_root_.smul_apply,_root_.smul_apply]
  refine congrArg (Turn.Draw.price p.1 • ·) ?_
  unfold Turn.Draw.contribution
  split
  · rename_i h
    exact packet_term g hv hw hj h.1.1 p.2 (h.2.1.symm ▸ hy) h.2.1 h.2.2 t
  rfl

include hp hv hw hj in
theorem series_eq (hy : ∀ y ∈ Y, y ∈ cone m N i (j+1)) (t : ℝ) (d : ℕ) :
    Turn.Draw.coefficient g η q Y d (fun _ => (t,v)) =
      Turn.Draw.coefficient g η q Y d (fun _ => (t,w)) := by
  have hs := (Turn.Draw.converges g η hp Y d).1
  rw [Turn.Draw.coefficient,ContinuousMultilinearMap.tsum_eval hs,ContinuousMultilinearMap.tsum_eval hs]
  exact tsum_congr (layer_eq g hv hw hj hy t d)

variable {x z : Activity F u r} (hx : (x,z) ∈ graph F u r q (cone m N (i+1) j))
    (T : Slot.Mass F u →L[ℝ] Slot.Mass F u)

include hx hj in
theorem transfer_eq (hy : ∀ y ∈ Y, y ∈ cone m N i (j+1)) (d : ℕ) :
    (Turn.Draw.expansion g η hp).terms Y d (fun _ => (0,Bundle.duplicate F u r T x)) =
    (Turn.Draw.expansion g η hp).terms Y d (fun _ => (0,Bundle.duplicate F u r T z)) := by
  rw [Bundle.duplicate_apply,Bundle.duplicate_apply]
  exact series_eq g hp (v := (x,Bundle.repeatAlong id T x.1))
    (w := (z,Bundle.repeatAlong id T z.1)) hx
    (fun _ hs => congrArg T (small hx hs)) hj hy 0 d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order
end

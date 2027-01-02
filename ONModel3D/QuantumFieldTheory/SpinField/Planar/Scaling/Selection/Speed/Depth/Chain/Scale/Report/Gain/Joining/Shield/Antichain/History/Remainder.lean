module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Top

/-! The discarded part of a finished history is bounded by its retained size times the final activity estimate, with one common denominator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Course

open Network Network.Flow Finset
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (index)
open Letter.Period.Magnetic.Report (zone)
open Letter.Period.Magnetic.Packing (Grid)
open Acceleration.Support (Space)
open Acceleration.Cluster (Scheme)
open Calibration.Parent (Length Entries)
open Precision.Circuit
open Precision.Circuit.Roster (Words)
open Precision.Partition (Objects)
open Translation.Packet (packets empty_packet)
open Turn.Draw (Marked)
open scoped Classical
attribute [local instance 2000] indexDecidable stopDecidable nodeDecidable

variable {κ B : Type} {F : Frame κ} {u v r H δ : ℝ} {m a j N : ℕ}
    {L : Experiment.Layout m} {A : Finset L.Index}
    {U V Y Z M : Finset Site}

set_option maxHeartbeats 1200000

variable [Fintype B] (C : Course F B m a u r H δ)
    (ha : ∀ x ∈ A, ∃ z, x = Sum.inr z) (g : (↥A → B) → ℝ)
local notation "w₀" => r*(1/2+δ)

open Precision (Activity)
open Precision.Circuit.Board (available terminalRate)
open Precision.Fast (On)
variable (D : Stock B F (r*(1/2+δ)) r L (C.area j) V)

variable {K q t : ℝ}

theorem terminal_error (he : ∀ x ∈ live A, x.val.1 < j) (hg : ∀ x, |g x| ≤ 1)
    (hq : 1 ≤ q) (hd : On q (C.pieces j) (C.d j) t)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hK : Activity.size C.W ≤ K) :
    |C.value ha g j D - C.leading ha g D / C.pressure| ≤
      ‖C.Q (C.area j)‖ * mass D * (terminalRate F B C.η r K H (C.area j) * t)
        / |C.pressure| := by
  rw [value,← sum_div,← sub_div,abs_div,leading,← sum_sub_distrib]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs ..).trans ?_) (abs_nonneg _)
  rw [mass,mul_sum,sum_mul]
  refine sum_le_sum fun i _ => ?_
  have he' : (waiting C.q C.kernel ha g j (D.frozen i) : Words B (C.area j) → ℝ) =
      fun _ => g (stops A ha (D.frozen i)) :=
    funext fun x => C.done_waiting ha g he (D.frozen i) x
  rw [he']
  exact Board.read_close C.scheme C.length C.η D.inside (D.prior i) (C.d j) C.W (C.Q _)
    _ hq hd ht ht' hK (fun _ => hg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Course
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Operation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Operation

/-! If each input can acquire at most one new active letter, every damped insertion and width change preserves the corresponding filtration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global

open Network Network.Flow MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open Real (exp)
open scoped Classical Topology
variable {κ I Z : Type} {F : Frame κ} {M : Model F} {m n k h₀ : ℕ}
    {η θ : Wide} {B : ℝ}
local notation "W" => Surface.State I Z M m

namespace Bound

variable {K : Kernel I Z M m} (h : Bound η θ h₀ B K)
    (used : Surface.State I Z M m → ℕ)
    (hs : ∀ a i x, K a i x ∈ Activation.grade used (used x+1)) {l : ℕ}

include hs in
theorem channel_mem (hn : h₀ ≤ n) (hk : k < n) (i : ℕ)
    {μ : N W} (hμ : μ ∈ Activation.grade used l) :
    (h.channel hn hk i).push μ ∈ Activation.grade used (l+1) := by
  intro f hf
  rw [Channel.push_eval]
  apply hμ
  intro x hx
  change N.eval _ (loss h.room n k x • K (Start.width h.room n (k+1)) i x) f = 0
  rw [map_smul,_root_.smul_apply]
  exact smul_eq_zero_of_right _ (hs _ i x f (fun y hy =>
    hf y (hy.trans (Nat.succ_le_succ hx))))

theorem pass_mem (n k : ℕ) {μ : N W} (hμ : μ ∈ Activation.grade used l) :
    pass h.room n k μ ∈ Activation.grade used (l+1) := by
  intro f hf
  rw [pass,N.eval_push]
  apply hμ
  intro w hw
  rw [N.pull_apply,id_eq,hf w (hw.trans (Nat.le_succ _)),mul_zero]

include hs in
theorem operation_local (n : ℕ) :
    (h.operation n).Local (Activation.grade used) where
  relax := fun _ _ _ hμ => h.pass_mem used _ _ hμ
  insert := by
    intro k i l μ hμ
    simp only [operation]
    split
    · exact h.channel_mem used hs _ _ i hμ
    · exact (Activation.grade used _).zero_mem

end Bound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global
end

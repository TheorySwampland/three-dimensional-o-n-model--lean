module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Summation

/-! Pair the complete spherical history with the Taylor coefficients at one terminal price. Absolute convergence is needed only for the final two series. -/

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

variable {a b c : Wide} {l j r : ℕ} {K : Kernel I Z M m} {T : Reading I Z M m}

open Letter.Period.Magnetic.Initial (Tested)
namespace Bound
variable (h : Bound η θ h₀ B K)

open Precision.Shuffle (advance follows splitAt coefficient sign)
variable (x : ℕ → N (Surface.State I Z M m)) (t : ℝ)

theorem terminal_read (hT : Scaled η θ T) (n k j : ℕ) (y : N W) :
    N.eval _ (h.terminal n k y) (T η j) = h.evaluate T n k j y :=
  lower_read hT le_rfl (width_lower ..) (width_upper ..) y j

theorem weighted (hd : Natural η θ K) (hT : Scaled η θ T) (hl : l ≤ n) (j : ℕ) :
    N.eval _ (h.reverse x t l) (T η j) =
      weightedRead (h.evaluate T n) (h.history x n) t l j := by
  rw [← h.recovered x t hd hl]
  exact Precision.Shuffle.weighted t (h.terminal n) (h.history x n)
    ((N.eval W).flip (T η j)).toLinearMap (h.evaluate T n)
    (fun k _ y => h.terminal_read hT n k j y)

theorem terminal_zero (n : ℕ) (T : Reading I Z M m) :
    h.evaluate T n 0 0 (h.history x n n 0 0) = N.eval _ (x n) (T θ 0) := by
  rw [h.history_zero]
  change N.eval _ (x n) (T (Start.width h.room (max n h₀) 0) 0) = _
  rw [width_zero]

theorem summable_pair (hd : Natural η θ K) (hT : Scaled η θ T)
    (hv : Velocity η θ K T) {y : N W} {f : Table.Map W}
    (hy : HasSum (h.reverse x t) y) (hf : HasSum (fun j => t^j • T η j) f)
    (hy' : Summable fun l => ‖h.reverse x t l‖) (hf' : Summable fun j => ‖t^j • T η j‖) :
    HasSum (fun n => N.eval _ (x n) (T θ 0)) (N.eval _ y f) := by
  have hq : HasSum (fun j => t^j • (N.eval W).flip (T η j)) ((N.eval W).flip f) := by
    simpa only [map_smul] using (N.eval W).flip.hasSum hf
  have hq' : Summable fun j => ‖t^j • (N.eval W).flip (T η j)‖ :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => by
      rw [← map_smul]
      exact (N.eval W).flip.le_opNorm _) (hf'.mul_left _)
  have hh := summation (h.history x) (h.paired hT hv)
    (fun n l _ => h.follows_history x n l) hy hq hy' hq'
    (fun n a ha => h.weighted x t hd hT ha (n-a))
  exact hh.congr_fun fun n => (h.terminal_zero x n T).symm

end Bound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global
end

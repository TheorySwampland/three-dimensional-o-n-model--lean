module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack.Real

/-! The same scalar table reads all separated supports and the empty diagram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack

open Finset Filter Metric Network Network.Flow Acceleration
open Acceleration.Support (Fiber Space)
open Acceleration.Register (Packet support subset_support)
open Acceleration.Cluster (Scheme site)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Placement (stack)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u r H δ : ℝ} {a m : ℕ}
    {X : Finset Site} {T : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide) (h : Packet H T)

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000

open Acceleration.Scalar (Hull embed test test_norm test_embed)
open Shield.Frontier.Letter.Activation.Record
open Real (exp)

open Acceleration.Start.Transfer.RealArc (sample)
open Scaling.Selection.Letter.Period.Magnetic.Placement (empty)
open Shield.Final.Frozen (points Row)

def Matches (F : Frame κ) (η : Wide) (v : Tape) (f : Flow.Family → ℝ) : Prop :=
  ∀ w, F.diagram.level η w * v w = f w

variable {o : F.Tables} {x : ℝ → Table.Map F.Tone}

theorem matched (ha : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o η.width) :
    ∀ᶠ t in 𝓝 (0:ℝ), Matches F η (Start.Transfer.RealArc.sample F o η x t)
      (Flow.value F.cost F.period_pos (F.put o η.width (x t)) η.width) := by
  have ht := ha.continuousAt.tendsto
  rw [h₀] at ht
  filter_upwards [((Slot.put_limit o η).comp ht).eventually
    (F.read o id measurable_id).eval] with t he w
  have hv : Start.Transfer.RealArc.sample F o η x t w = (F.read o id measurable_id).map
      (F.put o η.width (x t)) (η,w) := N.pre_apply ..
  rw [hv,mul_comm]
  exact he η w

theorem matched_points {v : Tape} {f : Flow.Family → ℝ} (hv : Matches F η v f)
    (w : ∀ X, Fiber F u r X) :
    read g η h v (points η w) = f (combined h w) :=
  (read_points g η h v w).trans (hv _)

theorem read_empty (he : Packet H ∅) {v : Tape} (hv : F.diagram.level η empty * v empty = 1)
    (y : Row F u r) :
    read g η he v y = 1 := by
  let w := fun X => Support.unit F u r X
  have hh := (realized g η he v).test.agree y (points η w) (fun _ hh => (notMem_empty _ hh).elim)
  rw [hh,read_points]
  exact hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack
end

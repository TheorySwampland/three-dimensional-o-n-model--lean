module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Connected.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.MarginActivation

/-! Erasing an arbitrary private label and lowering to the calibrated price commute with computing the reverse coefficient at that price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace

open Finset Network Network.Flow MeasureTheory
open scoped Classical
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Precision.Seed (Bare Mark)
open Activation.Record (marked marked_closed)
variable {κ I Z : Type} {F : Frame κ} {u r B C K : ℝ} {X Y V : Finset Site}
    {η θ a b : Wide}
set_option maxHeartbeats 500000
open Activation.Record (activation part)
open Acceleration.Start (includeCell drop)
open Translation.Reversal.Direct.Stack (erased)
variable {v : ℝ}

theorem erased_price [Fintype I] [DecidableEq I] [Fintype Z]
    (P : Kernels I Z F u r X η θ B C K) (ha : η.val < b.val) (hb : b.val < θ.val)
    (hu : u ≤ v) (x : ℕ → N (State I Z F u r X)) (Y : Finset Site) (n : ℕ) :
    erased η ha.le hu (N.reindex forget measurable_forget
        (((record P).tighten ha hb).activation x tracked measurable_tracked Y n)) =
      includeCell F r hu Subset.rfl (graphs ((record P).activation x tracked measurable_tracked Y n)) := by
  rw [← (record P).margin_activation ha hb x (closed P) tracked measurable_tracked Y n,erased]
  refine congrArg _ (N.ext fun f => ?_)
  simp only [graphs,Record.lower,drop,N.eval_push,N.eval_reindex]
  exact congrArg _ (Table.ext fun w => by
    simp only [N.pre_apply,N.pull_apply,id_eq,record,forget])

theorem graphs_nest (hx : X ⊆ V) (hu : u ≤ v) (x : N (State I Z F u r X)) :
    includeCell F r hu Subset.rfl (graphs (N.reindex (nest hx) (measurable_nest hx) x)) =
      includeCell F r le_rfl hx (includeCell F r hu Subset.rfl (graphs x)) := by
  apply N.ext
  intro f
  simp only [graphs,includeCell,N.eval_reindex]
  exact congrArg _ (Table.ext fun w => by simp only [N.pre_apply]; rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end

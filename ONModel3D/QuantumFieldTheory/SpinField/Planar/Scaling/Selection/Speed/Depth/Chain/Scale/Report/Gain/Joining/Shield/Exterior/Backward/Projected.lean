module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Backward.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Allowance

/-! Retaining the visited set or reserving a larger cost does not affect any residual power on the observed graph. This applies to the actual reverse coefficient of the labelled source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel

open Finset Filter Network Network.Flow
open Scaling.Selection.Letter.Period.Magnetic (N)
open Precision.Shuffle (splitAt sign)
open Acceleration.Start (damp)
open scoped Classical Topology

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ a : Wide} {X : Finset Site} {B : ℝ}
    {D : Record F W η θ B X} {T : Reading W}

set_option maxHeartbeats 900000

open Precision.Seed (Mark Bare)
open Joining.Translation.Reversal.Origin (reserved reserved_natural)
open Exterior.Collar (chart)

variable {u r : ℝ} (R : Bare F u r X η θ B) (C L : ℝ)
    (hf : 1 ≤ F.protect) (hu : u ≤ 1) (o : F.Tables) (y : ℝ → Table.Map F.Tone)
    (hn : R.Natural) (hs : AnalyticAt ℝ (Acceleration.Start.Transfer.RealArc.sample F o η y) 0)

local notation "D₀" => marked (reserved R C L)
local notation "T₀" => slice hf hu o y r X η
local notation "T₁" => chart hf hu r η o y X

include hn hs

theorem project_power (ha : η.val < a.val) (hb : a.val ≤ θ.val) (k n : ℕ) :
    residualPower D₀ T₀ k a n =
      N.pre Prod.snd measurable_snd (residualPower (plain R) T₁ k a n) := by
  induction k generalizing n with
  | zero => exact project_slice hf hu o y hs a n
  | succ k ih =>
    have h₁ := closed_natural (marked_closed _ (reserved_natural R C L hn))
    have h₂ := closed_natural (plain_closed R hn)
    have h₃ := slice_scaled hf hu o y (reserved R C L)
    have h₄ : (plain R).Scaled T₁ := plain_scaled R hf hu o y hs
    refine Table.ext fun w => ?_
    rw [N.pre_apply,power_value h₁ h₃ ha hb,power_value h₂ h₄ ha hb,ih (n+1),N.pre_apply]
    refine congrArg (· - _) (sum_congr rfl fun i _ => ?_)
    rw [ih]
    exact plain_visit R a i w _

theorem part_project (ha : η.val < a.val) (hb : a.val < θ.val)
    (x : ℕ → N (Mark F u r X)) (l n : ℕ) :
    partRead ((D₀).tighten ha hb) T₀ x l n =
      sign n * N.eval _ (N.reindex Prod.snd measurable_snd (x l))
        (residualPower (plain R) T₁ n θ 0) := by
  rw [reverse_seed (closed_natural (marked_closed _ (reserved_natural R C L hn)))
    (slice_scaled hf hu o y (reserved R C L)) ha hb,
    project_power R C L hf hu o y hn hs (ha.trans hb) le_rfl,N.eval_reindex]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel
end

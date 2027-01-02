module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Arrival

/-! The first summand at a fixed, possibly nonzero price uses the moving letter itself. This is an exact identity for the source before any limit in the parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel

open Finset Filter Network Network.Flow
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Space Fiber)
open Acceleration.Start (Source)
open Acceleration.Start.Transfer.RealArc (sample)
open Precision.Seed (Bare Mark)
open Joining.Translation.Reversal.Origin (Displays onChart initial_sum)
open scoped Classical Topology

variable {κ V A : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Frame κ} {η θ b : Wide} {X : Finset Site} {B r u : ℝ}
    (D : Bare F u r X η θ B) (S : Source F u r θ V) (v : V)
    (J : Site → A → V →L[ℝ] Space F (r/2) r {0})
    (U W : Site → A → Space F (r/2) r {0}) (c : ↥X → A)
    (ha : η.val < b.val) (hb : b.val < θ.val)
    (hf : 1 ≤ F.protect) (hu : u ≤ 1) (o : F.Tables) (y : ℝ → Table.Map F.Tone)
    {t : ℝ}

local notation "L₀" => slice hf hu o y r X η
local notation "D₀" => tighten (marked D) ha hb
local notation "V₀" => markedChart hf hu o y r X η
set_option maxHeartbeats 1200000

open Acceleration.Start (drop)

theorem residual_zero (hd : D.Natural) (hs : AnalyticAt ℝ (Acceleration.Start.Transfer.RealArc.sample F o η y) 0)
    (ha : η.val < b.val) (hb : b.val < θ.val) :
    residual (marked D) (L₀) b 0 = firstError hf hu o y D b := by
  let f := V₀ η 0
  have hi := (finite_equation (marked_closed D hd) f ha hb).2 b le_rfl hb.le 0
  have hn := closed_natural (marked_closed D hd)
  have ht := slice_scaled hf hu o y D
  have h₀ : (marked D).finite f b 0 = L₀ b 0 := by
    rw [slice_zero hf hu o y hs,finite,evolution,jet]
    exact marked_seed D 0 hf hu o y ha.le
  have he : L₀ b 1 = deriv (V₀ b) 0 := by
    have h : AnalyticAt ℝ (V₀ b) 0 := ((lift hf hu r X η b).analyticAt _).comp hs
    rw [slice_coeff hf hu o y hs,Arc.coeff,dite_eq_left h]
    exact h.choose_spec.hasDerivAt.deriv.symm
  refine Table.ext fun w => ?_
  have h := hi w
  rw [sum_range_one,Nat.cast_one,one_mul,Nat.sub_zero,h₀] at h
  change N.eval _ ((marked D).run b 0 w) (L₀ b 0) = (marked D).finite f b 1 w at h
  rw [residual_apply hn ht ha hb.le,sum_range_one,Nat.sub_zero,Nat.cast_one,one_mul,h]
  change _ - L₀ b 1 w = _
  rw [he]
  rfl

theorem cost_one (hd : D.Natural) (hs : AnalyticAt ℝ (Acceleration.Start.Transfer.RealArc.sample F o η y) 0) (t : ℝ) :
    cost D S v J U W c ha hb hf hu o y t 1 =
      t * N.eval _ (drop F u r X hb.le (initialGraph S W c)) (discrepancyTable hf hu o y D b) := by
  have hh := residual_scale (closed_natural (marked_closed D hd)) (slice_scaled hf hu o y D) ha hb
  have h₀ (μ : N (Mark F u r X)) :
      N.eval _ μ (residual (marked D) (L₀) θ 0) = N.eval _ ((marked D).lower hb.le μ) (residual (marked D) (L₀) b 0) := by
    rw [lower,N.eval_push]
    refine congrArg (N.eval _ μ) (Table.ext fun w => ?_)
    rw [N.pull_apply,id_eq]
    exact ((marked D).scale_iff _ _).mpr (hh.scale b θ le_rfl hb.le le_rfl 0) w |>.symm
  rw [cost,first hh,source_head,h₀,lower_stamp,residual_zero D hf hu o y hd hs ha hb,response_test]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel
end

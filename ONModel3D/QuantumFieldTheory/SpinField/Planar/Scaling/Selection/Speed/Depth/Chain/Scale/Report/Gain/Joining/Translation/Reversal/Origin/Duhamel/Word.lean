module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Pressed

/-! Measure each actual letter word with the original probe and the unmodified chart on its inverse row. The entire difference is the series of residual insertions. -/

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
local notation "μ" => labelledSource S v J U W t c
local notation "V₀" => markedChart hf hu o y r X η
set_option maxHeartbeats 1200000

def cost (t : ℝ) (n : ℕ) :=
  remainder (D₀) (residual (marked D) (L₀))
    (labelledSource S v J U W t c) t n

variable {O : ContinuousMultilinearMap ℝ (fun _ : ↥X => Space F (r/2) r {0}) ℝ}

theorem word (hd : D.Natural) (hS : AnalyticAt ℝ (Acceleration.Start.Transfer.RealArc.sample F o η y) 0)
    (ho : Displays θ (onChart hf hu r X η θ o y 0) O) (ht : t ≠ 0)
    (hr : Summable fun n => ‖t^n • (D₀).reverse (μ) n‖)
    (hs : Summable fun n => ‖t^n • L₀ b n‖)
    (he : forecast (L₀) b t = V₀ b t) :
    HasSum (cost D S v J U W c ha hb hf hu o y t)
      (O (fun i => W i.val (c i) + Precision.Seed.augmented J U W t i.val (c i) (t,v)) -
        Scaling.Selection.Letter.Period.Magnetic.N.eval _ (pressed D S v J U W t c ha hb) (V₀ b t)) := by
  have h₀ := closed_natural (marked_closed D hd)
  have hx := slice_scaled hf hu o y D
  have hi : HasSum (fun n => t^n * N.eval _ ((μ) n) (L₀ θ 0))
      (O (fun i => W i.val (c i) + Precision.Seed.augmented J U W t i.val (c i) (t,v))) := by
    rw [slice_zero hf hu o y hS]
    exact initial_sum S J W v c U ho ht
  have h := measured ((marked D).closed_tighten h₀ ha hb) (scaled_tighten hx ha hb)
    (residual_scale h₀ hx ha hb) (residual_difference h₀ hx ha hb) hi hr hs
  rw [he] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel
end

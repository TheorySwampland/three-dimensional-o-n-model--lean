module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Shrink.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Shrink.Velocity

/-! The derivative of each prescribed letter occurs in both readings and cancels. Only the initial letters pair with the true regional discrepancy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial

open Finset Network Network.Flow Filter
open Acceleration.Support (Fiber Space Carrier point)
open Letter.Period.Magnetic (N)
open Shield.Frontier.Letter.Activation.Record (discrepancyTable)
open Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice (jointResponse)
open Translation.Reversal.Origin (onChart)
open Precision.Seed (Bare)
open scoped Classical Topology

variable {κ : Type} {G : Frame κ} {u r B : ℝ} {X : Finset Site} {η β θ χ : Wide}
    (hA : 1 ≤ G.protect) (hu : u ≤ 1) (o : G.Tables) (z : ℝ → Table.Map G.Tone)
    (D : Bare G u r X η θ B) (ha : η.val < β.val) (hb : β.val < θ.val) (hχ : β.val < χ.val)
    (w : Fiber G u r X) {V : Finset Site} {v : ℝ}
    (hd : D.Natural) (h₀ : z 0 = G.slice o η.width) (hz : AnalyticAt ℝ z 0)
    {l : Filter ℝ} [l.NeBot] {f : ℂ → ℂ}
    {x : ∀ i : ↥V, ℝ → Space G v r {i.val}}

local notation "R₀" => frozenChart hA hu o z V v hχ.le w η
local notation "I₀" => jointResponse D ha.le hb.le w (onChart hA hu r X η β o z 0) V v χ hχ 0
local notation "x₀" => frozen (fun i => x i 0)

set_option maxHeartbeats 1100000

include hd h₀ hz in
theorem frozen_motion (hw : ∀ y : Frozen G v r V, Carrier G u r X (join w.val y))
    (hl : l ≤ 𝓝[≠] 0) (hf : AnalyticAt ℂ f 0)
    (hx : ∀ i, DifferentiableAt ℝ (x i) 0)
    (ht : ∀ᶠ t : ℝ in l, f t = ↑(N.eval _ (frozen (fun i => x i t)) (R₀ t)))
    (U : ∀ i : ↥V, Table.Map (Fiber G v r {i.val}))
    (he : ∀ i q, N.eval _ (frozen (Function.update (fun j => x j 0) i (point χ q))) (R₀ 0) =
      Slot.price G χ.val q.val * U i q) :
    ↑((∑ i : ↥V, N.eval _ (deriv (x i) 0) (U i)) + N.eval _ x₀ I₀) - coeff f 1 =
      ↑(N.eval _ x₀ (frozenLift V v hχ.le w (discrepancyTable hA hu o z D β))) := by
  have hr := (frozenChart_deriv hA hu o z V v hχ.le w h₀ hz).differentiableAt
  rw [frozen_velocity hl hf hx hr ht χ U he,← Complex.ofReal_sub,add_sub_add_left_eq_sub,
    ← map_sub,frozen_discrepancy hA hu o z D ha hb hχ w hd h₀ hz hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end

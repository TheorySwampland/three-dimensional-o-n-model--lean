module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Shrink.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Difference

/-! The lifted whole chart is analytic. Its initial test reads the unaltered physical graph at the price of the passive letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial

open Finset Network Network.Flow MeasureTheory
open Acceleration.Support (Fiber Carrier)
open Letter.Period.Magnetic (N)
open Shield.Frontier.Letter.Activation.Record (onChart_analytic)
open Shield.Frontier.Letter.Activation.Record.Arc (change_value)
open Translation.Reversal.Origin (onChart)
open scoped Classical Topology

variable {κ : Type} {G : Frame κ} {u r : ℝ} {X : Finset Site} {η β χ : Wide}
    (hA : 1 ≤ G.protect) (hu : u ≤ 1) (o : G.Tables) (z : ℝ → Table.Map G.Tone)
    (V : Finset Site) (v : ℝ) (hβ : β.val ≤ χ.val) (w : Fiber G u r X)

set_option maxHeartbeats 900000

def frozenChart (η : Wide) (t : ℝ) :=
  frozenLift V v hβ w (onChart hA hu r X η β o z t)

variable (h₀ : z 0 = G.slice o η.width) (hz : AnalyticAt ℝ z 0)

include h₀ hz in
theorem frozenChart_deriv :
    HasDerivAt (frozenChart hA hu o z V v hβ w η)
      (frozenLift V v hβ w (deriv (onChart hA hu r X η β o z) 0)) 0 :=
  (frozenLift V v hβ w).hasFDerivAt.comp_hasDerivAt 0
    (onChart_analytic hA hu o z r X η β h₀ hz).differentiableAt.hasDerivAt

variable {V v}

include h₀ hz in
theorem frozenChart_zero (ha : η.val ≤ β.val)
    (y : Frozen G v r V) (hy : Carrier G u r X (join w.val y)) :
    frozenPrice χ y * frozenChart hA hu o z V v hβ w η 0 y =
      Flow.value G.cost G.period_pos o η.width (join w.val y) := by
  rw [frozenChart,frozenLift_apply hβ w _ y hy,onChart]
  have he := (Direct.Stack.matched η hz h₀).self_of_nhds
  rw [h₀,G.put_slice] at he
  exact (change_value hA hu ha (Acceleration.Start.Transfer.RealArc.sample G o η z 0)
    (⟨join w.val y,hy⟩ : Fiber G u r X)).trans (he _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end

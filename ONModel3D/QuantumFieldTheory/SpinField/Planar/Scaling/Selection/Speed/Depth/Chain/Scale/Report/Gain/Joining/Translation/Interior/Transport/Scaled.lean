module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Transport.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Transport.Follow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Route.Body
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Difference

/-! The coefficient table of every marked reading scales with the graph price on all states. No support assumption is needed for this change of width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

open Finset Network Network.Flow MeasureTheory
open Acceleration.Support (Fiber Space)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Occupancy.Entry (matchesPin)
open scoped Classical

variable {κ Z : Type} {F : Frame κ} {u v r : ℝ} {X V : Finset Site}
    (p : ↥V → Z) (χ : Wide)

local notation "Front" => Label.State (Subtype fun i => i ∈ V) Z F u r X

set_option maxHeartbeats 800000

open Shield.Frontier.Letter.Activation.Record
open Joining.Translation.Reversal.Origin (onChart)
open Filter

variable {η θ : Wide} {U : ℝ → ∀ i : ↥V, Space F v r {i.val}}
    (hU : ∀ i, AnalyticAt ℝ (fun t => U t i) 0)
    (hA : 1 ≤ F.protect) (hu : u ≤ 1)
    (o : F.Tables) (y : ℝ → Table.Map F.Tone)
    (h₀ : y 0 = F.slice o η.width) (hy : AnalyticAt ℝ y 0)

def markedCurve (r : ℝ) (U : ℝ → ∀ i : ↥V, Space F v r {i.val}) (X : Finset Site)
    (η a : Wide) (t : ℝ) :=
  dressed p a χ (U t) (onChart hA hu r X η a o y t)

include h₀ hy hU in
theorem marked_analytic (X : Finset Site) (a : Wide) :
    AnalyticAt ℝ (markedCurve p χ hA hu o y r U X η a) 0 :=
  dressed_analytic p a χ hU (onChart_analytic hA hu o y r X η a h₀ hy)

variable [Fintype Z] {B C : ℝ} (D : Body (↥V) Z F u r X η θ B C)

include h₀ hy hU in
theorem marked_scaled (hχ : θ.val ≤ χ.val) (hV : V ⊆ X) (hv : v ≤ u) :
    D.record.Scaled (Arc.reading (markedCurve p χ hA hu o y r U X η) 0) := by
  constructor
  intro a b ha hab hb m w
  let L := fun z : Wide => Slot.price F z.val w.2.val • Table.eval w
  have hp := (Arc.expands (marked_analytic p χ hU hA hu o y h₀ hy X a)).map (L a)
  have hq := (Arc.expands (marked_analytic p χ hU hA hu o y h₀ hy X b)).map (L b)
  refine congrFun (hp.unique hq (Eventually.of_forall fun t => ?_)) m
  simp only [Function.comp_apply,L,_root_.smul_apply,smul_eq_mul,Table.eval_apply,markedCurve,dressed_at]
  split
  · refine collect_reprice (hab.trans (hb.trans hχ)) (hb.trans hχ) hV hv _ _ ?_ w.2
    intro z
    rw [onChart,onChart,Arc.change_value hA hu ha,Arc.change_value hA hu (ha.trans hab)]
  rw [mul_zero,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end

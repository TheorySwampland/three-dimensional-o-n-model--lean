module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Geometric

/-! Separate the unit column from the full period column, with
one correction acting on the defect and no fixed-direction hypothesis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local

open Network Network.Flow MeasureTheory
open Letter.Period.Magnetic (N)
open Support (Fiber)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r U T b : ℝ} {X : Finset Site}

open Speed.Depth.Radial.Magnetic.Word.Fold (positive_charge positive_apply positive_analytic)
open Network.Flow.Slot (Mass)

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {θ : Wide} (h : Slot.Room F u θ (F.ratio.val^3))
    (c : G →L[ℝ] Mass F u) {L : G →L[ℝ] G}

theorem arm_split (hL : |(1/2:ℝ)| * ‖L‖ < 1) (v : G) :
    h.armSum (Flow.spread c (Flow.powers (1/2) L)) v =
      unitArms h (c v) + correction h c L (L v-v) := by
  have hs := (h.armSum_powers c hL).mapL (ContinuousLinearMap.apply ℝ (Mass F u) v)
  have hu := (unitArms_sum h).mapL (ContinuousLinearMap.apply ℝ (Mass F u) (c v))
  have hc := (correction_sum h c hL).mapL
    (ContinuousLinearMap.apply ℝ (Mass F u) (L v-v))
  refine hs.unique ((hu.add hc).congr_fun fun n => ?_)
  symm
  change h.advance n (c v) + h.advance n (c (Chart.Phase.geometric L (.ofNat (n+1)) (L v-v))) =
    h.advance n (c ((L^(n+1)) v))
  rw [geometric_apply,map_add,map_add]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {b : E → G →L[ℝ] Mass F u} {M : E → G →L[ℝ] G}

theorem correction_analytic (hb : AnalyticAt ℝ b x) (hm : AnalyticAt ℝ M x)
    (hs : |(1/2:ℝ)| * ‖M x‖ < 1) :
    AnalyticAt ℝ (fun y => correction h (b y) (M y)) x := by
  have hp := (positive_analytic hs).comp hm
  have hc := (ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := G →L[ℝ] Mass F u)
    (F := Flow.Seq (G →L[ℝ] G) →L[ℝ] Flow.Seq (G →L[ℝ] Mass F u)) Flow.spread _).comp hb
  exact (ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := Flow.Seq (G →L[ℝ] Mass F u))
    (F := G →L[ℝ] Mass F u) h.armSum _).comp (Flow.analytic_apply hc hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local
end

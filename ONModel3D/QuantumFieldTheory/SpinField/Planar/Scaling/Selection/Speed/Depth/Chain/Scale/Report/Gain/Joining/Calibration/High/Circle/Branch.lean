module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Vary

/-! The decaying term uses one analytic operator followed by the
depth-dependent linear extraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle

open Critical Network Network.Flow Network.Flow.Slot Filter
open scoped Topology Ring

variable {E V U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {A : ℕ → E →L[ℝ] E} {T : Line E →L[ℝ] Line E}
    {F : V →L[ℝ] E} {C : V →L[ℝ] V} {r : E →L[ℝ] V}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {o : X}
    {G : X → V →L[ℝ] V} {R : X → E →L[ℝ] V}
    {w : X → E →L[ℝ] Line V} {P : Line V →L[ℝ] U} {S : U →L[ℝ] E}

variable [CompleteSpace V]

theorem feedback_analytic
    (hG : AnalyticAt ℝ G o) (hR : AnalyticAt ℝ R o) (hu : IsUnit (system T F (G o) (R o))) :
    AnalyticAt ℝ (fun x => feedback T F (G x) (R x)) o := by
  have hi := operator_inverse (system_analytic T F hG hR) hu
  have hb := ((Line.move (E := E) (F := V) 0).analyticAt _).comp hR
  exact analyticAt_const.add (analytic_comp analyticAt_const (analytic_comp analyticAt_const
    (analytic_comp hi (analytic_comp hb analyticAt_const))))

theorem output_analytic (ρ : ℝ) (S : U →L[ℝ] E)
    (hG : AnalyticAt ℝ G o) (hR : AnalyticAt ℝ R o) (hu : IsUnit (system T F (G o) (R o))) :
    AnalyticAt ℝ (fun x => output ρ (feedback T F (G x) (R x)) S) o := by
  have hf := feedback_analytic hG hR hu
  have he := ((extract (E := E) (G := E) ρ 0).analyticAt _).comp hf
  exact analytic_comp (analyticAt_const.sub he) analyticAt_const

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end

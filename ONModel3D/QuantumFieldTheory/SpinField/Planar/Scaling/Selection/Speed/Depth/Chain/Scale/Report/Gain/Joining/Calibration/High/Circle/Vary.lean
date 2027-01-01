module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Decompose
import Mathlib.Analysis.Normed.Operator.CompleteCodomain

/-! Analytic dependence on the two independently observed maps.
Only the inverse of the full system is used here. -/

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

theorem operator_inverse [CompleteSpace E] {f : X → E →L[ℝ] E}
    (hf : AnalyticAt ℝ f o) (hu : IsUnit (f o)) :
    AnalyticAt ℝ (fun x => (f x)⁻¹ʳ) o := by
  obtain ⟨u,he⟩ := hu
  have h : AnalyticAt ℝ Ring.inverse (f o) := he ▸ analyticAt_inverse u
  exact h.comp hf

theorem system_analytic (T : Line E →L[ℝ] Line E) (F : V →L[ℝ] E)
    (hG : AnalyticAt ℝ G o) (hR : AnalyticAt ℝ R o) :
    AnalyticAt ℝ (fun x => system T F (G x) (R x)) o := by
  have ha := ((Line.move (E := V) (F := V) 0).analyticAt _).comp hG
  have hb := ((Line.move (E := E) (F := V) 0).analyticAt _).comp hR
  exact ha.sub (analytic_comp hb analyticAt_const)

variable [CompleteSpace V]

theorem stream_analytic
    (hG : AnalyticAt ℝ G o) (hR : AnalyticAt ℝ R o) (hu : IsUnit (system T F (G o) (R o))) :
    AnalyticAt ℝ (fun x => stream T F (G x) (R x)) o := by
  have hi := operator_inverse (system_analytic T F hG hR) hu
  have hb := ((Line.move (E := E) (F := V) 0).analyticAt _).comp hR
  exact analytic_comp hi (analytic_comp hb analyticAt_const)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end

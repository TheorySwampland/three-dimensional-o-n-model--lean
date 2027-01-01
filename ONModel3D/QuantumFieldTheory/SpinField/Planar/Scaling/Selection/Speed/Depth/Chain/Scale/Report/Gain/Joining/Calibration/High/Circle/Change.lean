module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Vary

/-! The inverse determining the initial coordinates and the one
determining the transfer are taken at adjacent times. -/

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

theorem now_analytic (P : Line V →L[ℝ] U) (S : U →L[ℝ] E) (hw : AnalyticAt ℝ w o) :
    AnalyticAt ℝ (fun x => now P (w x) S) o :=
  analytic_comp analyticAt_const (analytic_comp hw analyticAt_const)

theorem previous_analytic (P : Line V →L[ℝ] U) (S : U →L[ℝ] E)
    (hw : AnalyticAt ℝ w o) :
    AnalyticAt ℝ (fun x => previous P (w x) S) o :=
  analytic_comp analyticAt_const
    (analytic_comp analyticAt_const (analytic_comp hw analyticAt_const))

variable [CompleteSpace U]

theorem start_analytic (hw : AnalyticAt ℝ w o) (h : IsUnit (now P (w o) S)) :
    AnalyticAt ℝ (fun x => start P (w x) S) o :=
  analytic_comp (operator_inverse (now_analytic P S hw) h)
    (analytic_comp analyticAt_const hw)

omit [CompleteSpace U] in
theorem matrix_powers {M : X → U →L[ℝ] U} (hm : AnalyticAt ℝ M o) (j : ℕ) :
    AnalyticAt ℝ (fun x => (M x)^j) o := by
  induction j with
  | zero => simp only [pow_zero]; exact analyticAt_const
  | succ j ih => simp only [pow_succ]; exact analytic_comp ih hm

theorem transfer_analytic (hw : AnalyticAt ℝ w o) (h : IsUnit (previous P (w o) S)) :
    AnalyticAt ℝ (fun x => transfer P (w x) S) o :=
  (operator_inverse (previous_analytic P S hw) h).mul (now_analytic P S hw)

theorem scaled_analytic (c : ℝ) (hw : AnalyticAt ℝ w o)
    (h : IsUnit (previous P (w o) S)) :
    AnalyticAt ℝ (fun x => c • transfer P (w x) S) o :=
  (transfer_analytic hw h).const_smul (c := c)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end

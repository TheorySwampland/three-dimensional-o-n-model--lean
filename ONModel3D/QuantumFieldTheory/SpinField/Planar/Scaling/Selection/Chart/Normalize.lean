module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Normed.Operator.Mul

/-! Normalize both analytic response fields by inverting the measured column at the reference point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart

open Filter
open scoped Topology

variable {G E U V H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {o : V}
    {A : V → G →L[ℝ] U} {M : V → G →L[ℝ] G} {P : U →L[ℝ] E} {J : G ≃L[ℝ] E}

theorem analytic_comp {K : V → U →L[ℝ] H} (hK : AnalyticAt ℝ K o) (hA : AnalyticAt ℝ A o) :
    AnalyticAt ℝ (fun v => (K v).comp (A v)) o :=
  ((ContinuousLinearMap.compL ℝ G U H).analyticAt_bilinear _).comp (hK.prod hA)

def relative (P : U →L[ℝ] E) (J : G ≃L[ℝ] E) (A : V → G →L[ℝ] U) (v : V) :
    G →L[ℝ] G :=
  J.symm.toContinuousLinearMap.comp (P.comp (A v))

def inverse (P : U →L[ℝ] E) (J : G ≃L[ℝ] E) (A : V → G →L[ℝ] U) (v : V) :
    E →L[ℝ] G :=
  (Ring.inverse (relative P J A v)).comp J.symm.toContinuousLinearMap

def table (P : U →L[ℝ] E) (J : G ≃L[ℝ] E) (A : V → G →L[ℝ] U) (v : V) :
    E →L[ℝ] U :=
  (A v).comp (inverse P J A v)

def drift (P : U →L[ℝ] E) (J : G ≃L[ℝ] E) (A : V → G →L[ℝ] U)
    (M : V → G →L[ℝ] G) (v : V) : E →L[ℝ] E :=
  ((P.comp (A v)).comp (M v)).comp (inverse P J A v)

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem drift_zero (P : U →L[ℝ] E) (J : G ≃L[ℝ] E) (A : V → G →L[ℝ] U) (hM : M o = 0) :
    drift P J A M o = 0 := by
  ext x
  simp [drift,hM]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem relative_one (hJ : P.comp (A o) = J.toContinuousLinearMap) :
    relative P J A o = 1 := by
  ext x
  rw [relative, hJ]
  exact J.symm_apply_apply x

theorem relative_analytic (P : U →L[ℝ] E) (J : G ≃L[ℝ] E) (hA : AnalyticAt ℝ A o) :
    AnalyticAt ℝ (relative P J A) o :=
  analytic_comp analyticAt_const (analytic_comp analyticAt_const hA)

variable [CompleteSpace G]

theorem inverse_analytic (hA : AnalyticAt ℝ A o) (hJ : P.comp (A o) = J.toContinuousLinearMap) :
    AnalyticAt ℝ (inverse P J A) o := by
  have hf : AnalyticAt ℝ Ring.inverse (relative P J A o) := by
    rw [relative_one hJ]
    exact analyticAt_inverse (1 : (G →L[ℝ] G)ˣ)
  exact analytic_comp (hf.comp (relative_analytic P J hA)) analyticAt_const

theorem cancellation (hA : AnalyticAt ℝ A o) (hJ : P.comp (A o) = J.toContinuousLinearMap) :
    ∀ᶠ v in 𝓝 o, (inverse P J A v).comp (P.comp (A v)) = ContinuousLinearMap.id ℝ G := by
  have hu : IsUnit (relative P J A o) := (relative_one hJ).symm ▸ isUnit_one
  filter_upwards [(relative_analytic P J hA).continuousAt.eventually (Units.isOpen.mem_nhds hu)]
    with v hv
  exact Ring.inverse_mul_cancel (relative P J A v) hv

theorem normalize (hA : AnalyticAt ℝ A o) (hM : AnalyticAt ℝ M o)
    (hJ : P.comp (A o) = J.toContinuousLinearMap) :
    AnalyticAt ℝ (table P J A) o ∧ AnalyticAt ℝ (drift P J A M) o ∧
    ∀ᶠ v in 𝓝 o, (table P J A v).comp (P.comp (A v)) = A v ∧
      (drift P J A M v).comp (P.comp (A v)) = (P.comp (A v)).comp (M v) := by
  have hi := inverse_analytic hA hJ
  refine ⟨analytic_comp hA hi,
    analytic_comp (analytic_comp (analytic_comp analyticAt_const hA) hM) hi, ?_⟩
  filter_upwards [cancellation hA hJ] with v hv
  simp only [table,drift,ContinuousLinearMap.comp_assoc,hv,ContinuousLinearMap.comp_id, and_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Coarse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Activity

/-! Analytic dependence on the complete complex activity field,
including each connected scalar correction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion


open Reference Finset Translation.Vacuum
open Real (exp)
open scoped Classical Topology

variable {I X E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G : Gas I} {S : Finset I} {rank : I → ℕ}
    {U : I → Finset X} {N : X → Finset X} {d : I → ℕ} {B : ℝ}
    {a : E → I → ℂ} {z : E}

theorem correction_analytic (h : Local G S U N d B (a z)) (rank : I → ℕ)
    (ha : ∀ i ∈ S, AnalyticAt ℂ (fun x => a x i) z)
    {t : Finset I} (ht : t ⊆ S) :
    AnalyticAt ℂ (fun x => correction G rank (a x) t) z := by
  have hx : AnalyticAt ℂ (fun x =>
      Gas.difference (Logarithm.value G rank (a x)) t) z := by
    refine analyticAt_fun_sum _ fun v hv => analyticAt_const.mul ?_
    have hs := (mem_powerset.mp hv).trans ht
    exact Logarithm.analytic rank (h.reserve.small.restrict hs) fun i hi => ha i (hs hi)
  exact hx.neg.cexp'.sub analyticAt_const

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]

def component (G : Gas I) (rank : I → ℕ) (a : E → I → ℂ)
    (v : I → E → F) (unit : F) : Atom I → E → F
  | .inl i => fun x => v i x - a x i • unit
  | .inr t => fun x => correction G rank (a x) t • unit

theorem component_analytic (h : Local G S U N d B (a z))
    (ha : ∀ i ∈ S, AnalyticAt ℂ (fun x => a x i) z)
    (rank : I → ℕ) {v : I → E → F} (unit : F) (hv : ∀ i ∈ S, AnalyticAt ℂ (v i) z)
    {i : Atom I} (hi : i ∈ atoms G S) :
    AnalyticAt ℂ (component G rank a v unit i) z := by
  rcases i with i|t
  · have hi := inl_mem_disjSum.mp hi
    exact (hv i hi).sub ((ha i hi).smul analyticAt_const)
  have ht := mem_powerset.mp (mem_filter.mp (inr_mem_disjSum.mp hi)).1
  exact (correction_analytic h rank ha ht).smul analyticAt_const

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion
end

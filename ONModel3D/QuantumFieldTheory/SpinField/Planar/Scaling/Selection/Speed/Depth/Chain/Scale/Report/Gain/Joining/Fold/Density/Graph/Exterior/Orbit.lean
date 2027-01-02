module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Roll
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Analytic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Resolve.System

/-! The response on the whole signed period axis, as a continuous linear map of the common right column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior

open Network Resolve
open scoped Topology

variable {D G E H : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {γ : ℝ} {o : H}

set_option maxHeartbeats 2800000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192

def orbit (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    (γ : ℝ) (M : G →L[ℝ] G) (Y : G →L[ℝ] E) :
    (D →L[ℝ] G) →L[ℝ] Both (D →L[ℝ] E) :=
  (roll D γ 0 Y).comp ((forward D γ M).prod (backward D γ M))

theorem orbit_sync (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    (hγ : γ ∈ Set.Ioc (0:ℝ) 1) (M : G →L[ℝ] G) (Y : G →L[ℝ] E) :
    sync.comp (orbit D γ M Y) = orbit D γ M Y :=
  ContinuousLinearMap.ext fun _ => sync_fixed (roll_matched hγ ..)

theorem pair_analytic {f g : H → D →L[ℝ] E}
    (hf : AnalyticAt ℝ f o) (hg : AnalyticAt ℝ g o) :
    AnalyticAt ℝ (fun z => (f z).prod (g z)) o := by
  have h := (Chart.analytic_comp (analyticAt_const (v := ContinuousLinearMap.inl ℝ E E))
    hf).add (Chart.analytic_comp (analyticAt_const (v := ContinuousLinearMap.inr ℝ E E)) hg)
  have he : (fun z => (ContinuousLinearMap.inl ℝ E E).comp (f z) +
      (ContinuousLinearMap.inr ℝ E E).comp (g z)) = (fun z => (f z).prod (g z)) := by
    funext z
    exact ContinuousLinearMap.ext fun _ => Prod.ext (add_zero _) (zero_add _)
  rw [← he]
  exact h

theorem orbit_analytic [CompleteSpace G]
    (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    {M : H → G →L[ℝ] G} {Y : H → G →L[ℝ] E}
    (hγ : γ ∈ Set.Ioo (0:ℝ) 1)
    (hm : AnalyticAt ℝ M o) (h₀ : M o = 1) (hy : AnalyticAt ℝ Y o) :
    AnalyticAt ℝ (fun z => orbit D γ (M z) (Y z)) o := by
  have ha : AnalyticAt ℝ (fun z => forward D γ (M z)) o :=
    (forward_analytic hγ).comp_of_eq hm h₀
  have hb : AnalyticAt ℝ (fun z => backward D γ (M z)) o :=
    (backward_analytic hγ).comp_of_eq hm h₀
  have hl := compose_layer (U' := Both (D →L[ℝ] G) →L[ℝ] Both (D →L[ℝ] E))
    hy (roll (E := G) (V := E) D γ 0)
  exact Chart.analytic_comp hl (pair_analytic ha hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior
end

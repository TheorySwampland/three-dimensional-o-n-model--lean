module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Probe.Curve

/-! For each direction evaluate the same analytic family of linear maps.
The unit norm bound pays for the last tangent evaluation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling.Actual

open Filter
open Shield.Frontier.Letter.Activation.Record.Arc (coeff expands)
open Residue (Expands)
open scoped Topology

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

open Acceleration.Start.Realization.Probe

variable {ι : Type} [Fintype ι] {π : E → ι → ℝ}
    {B : (ι → ℝ) → (ι → ℝ) →L[ℝ] ι → ℝ}

theorem velocity_coeff (hB : AnalyticAt ℝ B 0)
    (hπ : AnalyticAt ℝ π 0) (h₀ : π 0 = 0) :
    ∃ C ≥ (1:ℝ), ∀ v : E, ‖v‖ ≤ 1 → ∀ j : ℕ,
      ‖coeff 0 (velocity B (fun t : ℝ => π (t • v))) j‖ ≤ C^(j+1) := by
  have ha := analytic_vector hB hπ h₀
  obtain ⟨C,hC,h⟩ := ray_coeff ha
  refine ⟨C,hC,?_⟩
  intro v hv j
  let f := fun t : ℝ => vector B π (t • v)
  let γ := fun t : ℝ => π (t • v)
  have hl : AnalyticAt ℝ (fun t : ℝ => t • v) 0 := analyticAt_id.smul analyticAt_const
  have hf : AnalyticAt ℝ f 0 := ha.comp_of_eq hl (zero_smul ℝ v)
  have hγ : AnalyticAt ℝ γ 0 := hπ.comp_of_eq hl (zero_smul ℝ v)
  have hy : γ 0 = 0 := (congrArg π (zero_smul ℝ v)).trans h₀
  have he := (expands hf).map (ContinuousLinearMap.apply ℝ (ι → ℝ) v)
  have hh : coeff 0 (velocity B γ) j = coeff 0 f j v := by
    refine congrFun ((expands (analytic_velocity hB hγ hy)).unique he ?_) j
    filter_upwards [vector_line (B := B) hπ v] with t ht
    change velocity B γ (0+t) = f (0+t) v
    rw [zero_add]
    exact ht.symm
  rw [hh]
  exact ((coeff 0 f j).le_opNorm v).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hv).trans (h v hv j))

end Coupling.Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end

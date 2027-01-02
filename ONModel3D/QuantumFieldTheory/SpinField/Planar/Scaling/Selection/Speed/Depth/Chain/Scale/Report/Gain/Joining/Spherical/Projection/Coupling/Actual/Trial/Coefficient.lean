module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Scale.Composition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Restriction.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Coefficient

/-! The full Taylor series at the origin prices every coefficient on every
unit ray with a single geometric constant. -/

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

theorem ray_coeff {f : E → F} (hf : AnalyticAt ℝ f 0) :
    ∃ C ≥ (1:ℝ), ∀ v : E, ‖v‖ ≤ 1 → ∀ j : ℕ,
      ‖coeff 0 (fun t : ℝ => f (t • v)) j‖ ≤ C^(j+1) := by
  obtain ⟨p,A,B,hA,hB,hp,hq⟩ := Selection.Letter.Strip.series hf
  refine ⟨max A B,hA.trans (le_max_left _ _),?_⟩
  intro v hv j
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hp' : HasFPowerSeriesAt f p (L 0) := by rwa [map_zero]
  have he : Expands (f ∘ L) (p.compContinuousLinearMap L).coeff :=
    Residue.Restriction.expands_coeff hp'.compContinuousLinearMap
  have ht : AnalyticAt ℝ (f ∘ L) 0 := hf.comp_of_eq (L.analyticAt 0) (map_zero _)
  have hm : coeff 0 (f ∘ L) j = p j (fun _ => v) := by
    have eq := (expands ht).unique he (by filter_upwards with t; rw [zero_add])
    rw [eq,FormalMultilinearSeries.coeff,FormalMultilinearSeries.compContinuousLinearMap_apply]
    apply congrArg
    funext i
    change L 1 = v
    simp [L]
  change ‖coeff 0 (f ∘ L) j‖ ≤ _
  rw [hm,pow_succ']
  refine ((p j).le_opNorm (fun _ => v)).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀
    (fun _ _ => norm_nonneg _) (fun _ _ => hv))).trans ((hq j).trans ?_)
  exact mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ (zero_le_one.trans hA)
    (le_max_left _ _) _) (pow_nonneg (zero_le_one.trans hA) _) (hB.le.trans (le_max_right _ _))

end Coupling.Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end

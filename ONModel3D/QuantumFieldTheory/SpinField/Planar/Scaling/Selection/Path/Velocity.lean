module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Variation
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! In finite dimension, absolute continuity from the origin suffices
for a control. All coordinate velocities are taken on one full measure set. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path

open Filter Set MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem Travel.of_ac {v : ℝ → E} (h₀ : v 0 = 0) (h : AbsolutelyContinuousOnInterval v 0 1) :
    Travel v (deriv v) := by
  let ι := Fin (Module.finrank ℝ E)
  let b : E ≃L[ℝ] (ι → ℝ) := (Module.finBasis ℝ E).equivFunL
  let L (i : ι) : E →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp b.toContinuousLinearMap
  have hc (i : ι) := (L i).lipschitzWith.comp_absolutelyContinuousOnInterval h
  have hd : ∀ᵐ u : ℝ, ∀ i : ι, u ∈ uIcc (0 : ℝ) 1 → DifferentiableAt ℝ (L i ∘ v) u :=
    ae_all_iff.mpr fun i => (hc i).ae_differentiableAt
  have hv : ∀ᵐ u : ℝ, u ∈ uIcc (0 : ℝ) 1 → HasDerivAt v (deriv v u) u := by
    filter_upwards [hd] with u hu hu'
    have hb : HasDerivAt (b ∘ v) (fun i => deriv (L i ∘ v) u) u :=
      hasDerivAt_pi.mpr fun i => (hu i hu').hasDerivAt
    have hdb := (b.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u hb).differentiableAt
    rw [show b.symm.toContinuousLinearMap ∘ (b ∘ v) = v by ext t; exact b.symm_apply_apply _] at hdb
    exact hdb.hasDerivAt
  refine ⟨h₀, h, by simpa only [uIcc_of_le zero_le_one] using hv, ?_⟩
  have hi (i : ι) : IntervalIntegrable (fun u => b (deriv v u) i) volume 0 1 := by
    apply (hc i).intervalIntegrable_deriv.congr_ae
    filter_upwards [ae_restrict_of_ae hv, ae_restrict_mem measurableSet_uIoc] with u hu hu'
    exact ((L i).hasFDerivAt.comp_hasDerivAt u (hu (uIoc_subset_uIcc hu'))).deriv
  exact ⟨b.integrable_comp_iff.mp (Integrable.of_eval fun i => (hi i).1),
    b.integrable_comp_iff.mp (Integrable.of_eval fun i => (hi i).2)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path

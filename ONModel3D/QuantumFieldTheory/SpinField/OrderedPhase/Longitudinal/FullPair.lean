module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.BlockSample
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.PolynomialWave
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.UnitNewton
import Mathlib.Tactic.Ring

/-! Polarization of the cube readings in longitudinal-zero/proof.md,
lines 33 and 108–112. The normalization of the mixed moment is the same
unit-cube Newton integral as in the square limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open scoped Topology InnerProductSpace

variable {N : ℕ+} {F G : Spin N → ℝ}

private theorem integrable_origin (ν : ProbabilityMeasure (SpinConfiguration N))
    (hF : Continuous F) : Integrable (fun σ => F (σ 0)) ν.toMeasure :=
  (hF.comp (continuous_apply 0)).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem fullSample_add (ν : ProbabilityMeasure (SpinConfiguration N))
    (hF : Continuous F) (hG : Continuous G) (n : ℕ) (σ : SpinConfiguration N) :
    fullSample ν (F + G) n σ = fullSample ν F n σ + fullSample ν G n σ := by
  simp only [fullSample, weightedSample, Pi.add_apply, one_mul,
    integral_add (integrable_origin ν hF) (integrable_origin ν hG)]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem fullSample_sub (ν : ProbabilityMeasure (SpinConfiguration N))
    (hF : Continuous F) (hG : Continuous G) (n : ℕ) (σ : SpinConfiguration N) :
    fullSample ν (F - G) n σ = fullSample ν F n σ - fullSample ν G n σ := by
  simp only [fullSample, weightedSample, Pi.sub_apply, one_mul,
    integral_sub (integrable_origin ν hF) (integrable_origin ν hG)]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem fullSample_smul (ν : ProbabilityMeasure (SpinConfiguration N)) (F : Spin N → ℝ)
    (c : ℝ) (n : ℕ) (σ : SpinConfiguration N) :
    fullSample ν (c • F) n σ = c * fullSample ν F n σ := by
  simp only [fullSample, weightedSample, Pi.smul_apply, smul_eq_mul, one_mul,
    integral_const_mul, ← mul_sub, ← Finset.mul_sum]
  rw [mul_left_comm]

theorem tendsto_full_pair_of_square {ν : ProbabilityMeasure (SpinConfiguration N)}
    {W : (Spin N → ℝ) →ₗ[ℝ] SpinSpace (PolynomialField.width N)}
    (hs : ∀ P, DegreeLE 4 P → Tendsto
      (fun n => ∫ σ, (fullSample ν P n σ)^2 ∂ν.toMeasure) atTop (𝓝 (‖W P‖^2 * unitNewton)))
    (hF : DegreeLE 4 F) (hG : DegreeLE 4 G) :
    Tendsto (fun n => ∫ σ, fullSample ν F n σ * fullSample ν G n σ ∂ν.toMeasure)
      atTop (𝓝 (⟪W F, W G⟫_ℝ * unitNewton)) := by
  have ht := (((hs (F + G) (hF.add hG)).sub (hs F hF)).sub (hs G hG)).div_const 2
  have he : (‖W (F + G)‖^2 * unitNewton - ‖W F‖^2 * unitNewton - ‖W G‖^2 * unitNewton) / 2 =
      ⟪W F, W G⟫_ℝ * unitNewton := by
    rw [map_add, norm_add_sq_real]
    ring
  rw [he] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  have hi (P : Spin N → ℝ) (hP : DegreeLE 4 P) :
      Integrable (fun σ => (fullSample ν P n σ)^2) ν.toMeasure :=
    ((continuous_fullSample ν hP.isPolynomial.continuous n).pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have ha := hi (F + G) (hF.add hG)
  have hf := hi F hF
  rw [← integral_sub ha hf, ← integral_sub (ha.sub' hf) (hi G hG), ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  simp only [fullSample_add ν hF.isPolynomial.continuous hG.isPolynomial.continuous]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end

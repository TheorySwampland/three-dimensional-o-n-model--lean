module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Fluctuation
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Scalar
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Magnetization
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The first moment vanishes exactly at every positive real scale. Any
full field limit therefore has zero mean on every vector test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace

open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {v : SpinSpace N}

theorem mean_spin_eq (hν : IsTranslationInvariant ν) (x : Site) :
    (∫ σ, (σ x).val ∂ν.toMeasure) = magnetization ν := by
  have he := integral_map (hν x).aemeasurable
    (continuous_spin N 0).aestronglyMeasurable
  rw [(hν x).map_eq] at he
  simpa only [add_zero, magnetization] using he.symm

theorem integral_atom_zero (hν : IsTranslationInvariant ν) (hv : magnetization ν = v)
    (R : Scale) (x : Site) (f : SpinTest N) :
    (∫ σ, atom v R σ x f ∂ν.toMeasure) = 0 := by
  let L := innerSL ℝ (f (samplePoint R x))
  simp only [atom_apply]
  rw [integral_const_mul]
  have h : (∫ σ, L ((σ x).val - v) ∂ν.toMeasure) = 0 := by
    rw [L.integral_comp_comm (φ := fun σ : SpinConfiguration N => (σ x).val - v)
      ((integrable_spin ν x).sub (integrable_const v)),
      integral_sub (integrable_spin ν x) (integrable_const v), mean_spin_eq hν x,
      hv, integral_const, probReal_univ, one_smul, sub_self, map_zero]
  exact (congrArg (fun z : ℝ => R.val ^ (-(5 : ℝ) / 2) * z) h).trans (mul_zero _)

theorem integral_fluctuation_zero (hν : IsTranslationInvariant ν) (hv : magnetization ν = v)
    (R : Scale) (f : SpinTest N) :
    (∫ σ, fluctuation v R σ f ∂ν.toMeasure) = 0 := by
  have ht : HasSum (fun x => ∫ σ, atom v R σ x f ∂ν.toMeasure)
      (∫ σ, fluctuation v R σ f ∂ν.toMeasure) := by
    refine hasSum_integral_of_dominated_convergence
      (fun x _ => atomWeight v R x * sampleSeminorm N f) (fun x => ?_)
      (fun x => Eventually.of_forall fun σ => norm_atom_le v R σ x f)
      (Eventually.of_forall fun _ => (summable_atomWeight v R).mul_right _)
      (integrable_const _) (Eventually.of_forall fun σ => ?_)
    · exact ((continuous_eval_const f).comp (continuous_atom v R x)).aestronglyMeasurable
    · exact (hasSum_atom v R σ).mapL (ContinuousLinearMap.applyₗ ℝ (RingHom.id ℝ) f)
  simp only [integral_atom_zero hν hv] at ht
  exact ht.unique hasSum_zero

theorem integral_fluctuation_law_zero (hν : IsTranslationInvariant ν) (hv : magnetization ν = v)
    (R : Scale) (f : SpinTest N) :
    (∫ ω, ω f ∂(ν.map (fluctuation v R)).toMeasure) = 0 := by
  have he : Continuous fun ω : Field N => ω f := continuous_eval_const f
  rw [ProbabilityMeasure.toMeasure_map, integral_map
    (continuous_fluctuation v R).measurable.aemeasurable he.aestronglyMeasurable]
  exact integral_fluctuation_zero hν hv R f

theorem integral_limit_zero (hν : IsTranslationInvariant ν) (hv : magnetization ν = v)
    {μ : FieldLaw N} (hl : HasFieldLimit atTop (fun R => ν.map (fluctuation v R)) μ)
    (f : SpinTest N) : (∫ ω, ω f ∂μ.toMeasure) = 0 := by
  have ht := (hl.2 1 (fun _ => f)).2.2
  simp only [mixedMoment, Fin.prod_univ_one, integral_fluctuation_law_zero hν hv] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- For these fields the first moment and integrability assertions at finite
scale need no additional input. -/
theorem zero_limit_of_higher_moments (hν : IsTranslationInvariant ν) (hv : magnetization ν = v)
    (hw : Tendsto (fun R => ν.map (fluctuation v R)) atTop (𝓝 (zeroLaw N)))
    (hp : ∀ (k : ℕ) (f : Fin (k+2) → SpinTest N),
      Tendsto (fun R => ∫ σ, ∏ i, fluctuation v R σ (f i) ∂ν.toMeasure) atTop (𝓝 0)) :
    HasFieldLimit atTop (fun R => ν.map (fluctuation v R)) (zeroLaw N) := by
  rw [hasFieldLimit_zeroLaw_iff]
  refine ⟨hw, fun n f => ⟨fun R => integrable_fluctuation_product ν v R f, ?_⟩⟩
  simp only [mixedMoment_fluctuation]
  cases n with
  | zero =>
    change Tendsto (fun R => ∫ σ, ∏ i : Fin 1, fluctuation v R σ (f i) ∂ν.toMeasure)
      atTop (𝓝 0)
    simp only [Fin.prod_univ_one, integral_fluctuation_zero hν hv]
    exact tendsto_const_nhds
  | succ k => exact hp k f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end

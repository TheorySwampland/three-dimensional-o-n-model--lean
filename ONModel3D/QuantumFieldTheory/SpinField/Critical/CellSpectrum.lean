module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.TorusDensity
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Fejer
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! The density on the angular period cube and its exact Fourier
normalization, obtained from the Radon–Nikodym derivative on the torus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter Real Set UnitAddTorus QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open scoped ENNReal Classical

def toFrequency (p : Point 2) : FrequencyTorus := fun i => toPhase (p i)

theorem continuous_toFrequency : Continuous toFrequency :=
  continuous_pi fun i => continuous_toPhase.comp (continuous_apply i)

theorem toFrequency_map :
    (volume.restrict frequencyCell).map toFrequency =
      ENNReal.ofReal ((2*π)^3) • torusHaar (Fin 3) := by
  rw [frequencyCell,volume_pi,Measure.restrict_pi_pi]
  let c := ENNReal.ofReal (2*π)
  have : IsFiniteMeasure (c • phaseHaar) := by
    constructor
    change c * phaseHaar univ < ∞
    rw [measure_univ,mul_one]
    exact ENNReal.ofReal_lt_top
  have hp : MeasurePreserving toPhase (volume.restrict (Icc (-π) π)) (c • phaseHaar) :=
    ⟨continuous_toPhase.measurable,toPhase_map_volume⟩
  have he := measurePreserving_pi (fun _ : Fin 3 => volume.restrict (Icc (-π) π))
    (fun _ => c • phaseHaar) (f := fun _ => toPhase) (fun _ => hp)
  unfold toFrequency
  rw [he.map_eq]
  apply Measure.pi_eq
  intro s _
  simp only [torusHaar,smul_apply,Measure.pi_pi,smul_eq_mul,
    Finset.prod_mul_distrib,Fin.prod_const,ENNReal.ofReal_pow (by positivity : 0 ≤ 2*π)]
  rfl

theorem mFourier_toFrequency (z : Site) (p : Point 2) :
    mFourier z (toFrequency p) = planeWave p (latticePoint 1 z) := by
  simp only [mFourier,ContinuousMap.coe_mk,toFrequency,toPhase,fourier_coe_apply,
    planeWave,latticePoint,one_mul,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  push_cast
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  field_simp

def torusDensity (ρ : ProbabilityMeasure FrequencyTorus) (q : FrequencyTorus) : ℝ :=
  (ρ.toMeasure.rnDeriv (torusHaar (Fin 3)) q).toReal

theorem measurable_torusDensity (ρ : ProbabilityMeasure FrequencyTorus) :
    Measurable (torusDensity ρ) := (Measure.measurable_rnDeriv _ _).ennreal_toReal

def cellDensity (ρ : ProbabilityMeasure FrequencyTorus) : Point 2 → ℝ :=
  frequencyCell.indicator fun p => ((2*π)^3)⁻¹ * torusDensity ρ (toFrequency p)

theorem cellDensity_nonneg (ρ : ProbabilityMeasure FrequencyTorus) (p : Point 2) :
    0 ≤ cellDensity ρ p :=
  Set.indicator_nonneg (fun _ _ => mul_nonneg (by positivity) ENNReal.toReal_nonneg) p

theorem cellDensity_support (ρ : ProbabilityMeasure FrequencyTorus) (p : Point 2)
    (hp : p ∉ frequencyCell) : cellDensity ρ p = 0 := Set.indicator_of_notMem hp _

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {ρ : ProbabilityMeasure FrequencyTorus}

theorem integrable_cellDensity (hρ : ρ.toMeasure ≪ torusHaar (Fin 3)) :
    Integrable (cellDensity ρ) := by
  have hi : Integrable (torusDensity ρ) (torusHaar (Fin 3)) := by
    unfold torusDensity
    simpa only [mul_one] using
      (integrable_toReal_rnDeriv_mul_iff hρ).mpr (integrable_const (1:ℝ))
  have hmap : Integrable (torusDensity ρ) ((volume.restrict frequencyCell).map toFrequency) := by
    rw [toFrequency_map]
    exact hi.smul_measure ENNReal.ofReal_ne_top
  apply IntegrableOn.integrable_indicator _ frequencyCell_compact.measurableSet
  exact (hmap.comp_measurable continuous_toFrequency.measurable).const_mul _

theorem integral_cellDensity (hρ : ρ.toMeasure ≪ torusHaar (Fin 3))
    {G : FrequencyTorus → ℝ} (hG : Measurable G) :
    (∫ p, cellDensity ρ p * G (toFrequency p)) = ∫ q, G q ∂ρ.toMeasure := by
  let U (q) := torusDensity ρ q * G q
  have hm : Measurable U := (measurable_torusDensity ρ).mul hG
  have he (p : Point 2) : cellDensity ρ p * G (toFrequency p) =
      frequencyCell.indicator (fun p => ((2*π)^3)⁻¹ * U (toFrequency p)) p := by
    by_cases h : p ∈ frequencyCell <;> simp [cellDensity,h,U,mul_assoc]
  simp only [he]
  rw [integral_indicator frequencyCell_compact.measurableSet,integral_const_mul,
    ← integral_map continuous_toFrequency.measurable.aemeasurable hm.aestronglyMeasurable,
    toFrequency_map,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    inv_mul_cancel_left₀ (by positivity : (2*π)^3 ≠ 0)]
  exact integral_toReal_rnDeriv_mul hρ

theorem RepresentsSpinCorrelation.spinSpectrum (h : RepresentsSpinCorrelation ν ρ)
    (hr : IsReflectionPositiveState ν.toMeasure) (hs : IsSpinSymmetric ν) :
    SpinSpectrum ν (cellDensity ρ) := by
  have hρ := h.absolutelyContinuous hr hs
  refine ⟨integrable_cellDensity hρ,Eventually.of_forall (cellDensity_nonneg ρ),fun z => ?_⟩
  have he := integral_cellDensity hρ (Complex.continuous_re.comp (mFourier z).continuous).measurable
  have hi := (mFourier z).continuous.integrable_of_hasCompactSupport
    (μ := ρ.toMeasure) (.of_compactSpace _)
  simp only [Function.comp_apply,mFourier_toFrequency] at he
  rw [he]
  exact ((Complex.reCLM.integral_comp_comm hi).trans
    ((congrArg Complex.re (h z)).trans (Complex.ofReal_re _))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ConditionalDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Identify the normal conditional measure, not only its moments,
and obtain absolute continuity relative to the transverse marginal
times Haar probability on the normal circle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter Real Set ProbabilityTheory
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open scoped ENNReal

def phaseLaw (g : ℝ → ℝ) : Measure UnitAddCircle :=
  ((volume.restrict (Icc (-π) π)).withDensity fun x => ENNReal.ofReal (g x)).map toPhase

theorem phaseLaw_ac (g : ℝ → ℝ) :
    phaseLaw g ≪ AddCircle.haarAddCircle := by
  have h := (withDensity_absolutelyContinuous (volume.restrict (Icc (-π) π))
    (fun x => ENNReal.ofReal (g x))).map continuous_toPhase.measurable
  rw [toPhase_map_volume] at h
  exact h.trans ((Measure.AbsolutelyContinuous.refl _).smul_left _)

variable {c : ℕ → ℝ} {g : ℝ → ℝ}

theorem AngularDensity.phaseLaw_mode (h : AngularDensity c g) (n : ℕ) :
    (∫ t, fourier (n:ℤ) t ∂phaseLaw g) = (c n : ℂ) := by
  rw [phaseLaw,integral_map continuous_toPhase.measurable.aemeasurable
    (fourier (n:ℤ)).continuous.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ h.integrable.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h.nonneg _),fourier_toPhase]
  exact h.coefficient n

theorem AngularDensity.measure_eq {m : Measure UnitAddCircle} [IsFiniteMeasure m]
    (h : AngularDensity c g) (hm : ∀ n : ℕ, (∫ t, fourier (n:ℤ) t ∂m) = (c n : ℂ)) :
    m = phaseLaw g := by
  have : IsFiniteMeasure ((volume.restrict (Icc (-π) π)).withDensity
      fun x => ENNReal.ofReal (g x)) :=
    isFiniteMeasure_withDensity_ofReal h.integrable.hasFiniteIntegral
  have : IsFiniteMeasure (phaseLaw g) := by unfold phaseLaw; infer_instance
  exact circle_measure_eq_of_modes fun n => (hm n).trans (h.phaseLaw_mode n).symm

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {ρ : ProbabilityMeasure FrequencyTorus} {u : Fin 2 → Site} {v : Site}

theorem FrameReflection.conditional_phaseLaw (h : FrameReflection ν u v)
    (hρ : RepresentsSpinCorrelation ν ρ) (hr : IsReflectionPositiveState ν.toMeasure)
    (hs : IsSpinSymmetric ν) :
    let μ := (frameLaw ρ u v).toMeasure
    ∀ᵐ q ∂μ.fst, ∃ g, AngularDensity (fun n => (conditionalMode μ q n).re) g ∧
      μ.condKernel q = phaseLaw g := by
  let μ := (frameLaw ρ u v).toMeasure
  filter_upwards [h.conditional_density hρ hr hs] with q hq
  obtain ⟨hre,g,hg⟩ := hq
  refine ⟨g,hg,hg.measure_eq fun n => ?_⟩
  exact Complex.ext (Complex.ofReal_re _).symm ((hre n).trans (Complex.ofReal_im _).symm)

theorem FrameReflection.absolutelyContinuous (h : FrameReflection ν u v)
    (hρ : RepresentsSpinCorrelation ν ρ) (hr : IsReflectionPositiveState ν.toMeasure)
    (hs : IsSpinSymmetric ν) :
    let μ := (frameLaw ρ u v).toMeasure
    μ ≪ μ.fst.prod AddCircle.haarAddCircle := by
  let μ := (frameLaw ρ u v).toMeasure
  have ha : ∀ᵐ q ∂μ.fst, μ.condKernel q ≪
      (Kernel.const TransverseTorus (AddCircle.haarAddCircle : Measure UnitAddCircle)) q := by
    filter_upwards [h.conditional_phaseLaw hρ hr hs] with q hq
    obtain ⟨g,_,he⟩ := hq
    rw [he, Kernel.const_apply]
    exact phaseLaw_ac g
  have hprod := Measure.AbsolutelyContinuous.compProd_right ha
  rw [Measure.compProd_const,μ.disintegrate μ.condKernel] at hprod
  exact hprod

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! A positive law of bounded time delays. The coefficient of the
radial derivative is its exponential moment. This identity lets an
exponential comparison function pass through the delay average exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

/-- In the two-shoulder experiment the delays are log κ and log (κ + 2),
chosen with equal probability at the same κ. -/
structure Delay where
  law : ProbabilityMeasure ℝ
  length : ℝ
  nonneg : 0 ≤ length
  support : ∀ᵐ u ∂law.toMeasure, u ∈ Icc 0 length

namespace Delay

variable (D : Delay) {f g : ℝ → ℝ}

/-- Mean over the delayed time labels. -/
def average (f : ℝ → ℝ) (s : ℝ) : ℝ := ∫ u, f (s + u) ∂D.law.toMeasure

/-- Radial coefficient in the loop identity. -/
def coefficient : ℝ := ∫ u, Real.exp u ∂D.law.toMeasure

theorem integrable (hf : Continuous f) : Integrable f D.law.toMeasure := by
  have h := hf.continuousOn.integrableOn_compact (μ := D.law.toMeasure) (isCompact_Icc (a := 0) (b := D.length))
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem D.support] at h

theorem continuous_average (hf : Continuous f) : Continuous (D.average f) := by
  have h := continuous_parametric_integral_of_continuous (μ := D.law.toMeasure)
    (f := fun s u : ℝ => f (s + u)) (hf.comp (continuous_fst.add continuous_snd))
    (isCompact_Icc (a := 0) (b := D.length))
  rw [Measure.restrict_eq_self_of_ae_mem D.support] at h
  exact h

theorem positive : 0 < D.coefficient := by
  have h : (1 : ℝ) ≤ D.coefficient := by
    simpa only [coefficient, integral_const, probReal_univ, one_smul] using
      integral_mono_ae (integrable_const (1 : ℝ)) (D.integrable Real.continuous_exp)
        (D.support.mono fun _ hu => Real.one_le_exp_iff.mpr hu.1)
  exact zero_lt_one.trans_le h

theorem average_const (c s : ℝ) : D.average (fun _ => c) s = c := by
  simp [average]

theorem average_add_const (hf : Continuous f) (c s : ℝ) :
    D.average (fun t => f t + c) s = D.average f s + c := by
  have hi : Integrable (fun u => f (s + u)) D.law.toMeasure :=
    D.integrable (hf.comp (continuous_const.add continuous_id))
  rw [average, integral_add hi (integrable_const c)]
  simp [average]

theorem average_sub (hf : Continuous f) (hg : Continuous g) (s : ℝ) :
    D.average (fun t => f t - g t) s = D.average f s - D.average g s :=
  integral_sub (D.integrable (hf.comp (continuous_const.add continuous_id)))
    (D.integrable (hg.comp (continuous_const.add continuous_id)))

theorem average_le (hf : Continuous f) (hg : Continuous g) (s : ℝ)
    (h : ∀ t ∈ Icc s (s + D.length), f t ≤ g t) : D.average f s ≤ D.average g s := by
  refine integral_mono_ae (D.integrable (hf.comp (continuous_const.add continuous_id)))
    (D.integrable (hg.comp (continuous_const.add continuous_id))) ?_
  filter_upwards [D.support] with u hu
  exact h (s + u) ⟨le_add_of_nonneg_right hu.1, add_le_add le_rfl hu.2⟩

theorem average_exp (c s : ℝ) :
    D.average (fun t => c * Real.exp t) s = c * D.coefficient * Real.exp s := by
  simp only [average, Real.exp_add, integral_const_mul, coefficient]
  ring

/-- Integrating the delayed exponential from the initial time loses
exactly its initial value, with the same coefficient as in the loop. -/
theorem integral_average_exp (c s : ℝ) :
    (∫ t in (0 : ℝ)..s, D.average (fun x => c * Real.exp x) t) =
      D.coefficient * (c * Real.exp s - c) := by
  simp only [average_exp, intervalIntegral.integral_const_mul, integral_exp, Real.exp_zero]
  ring

end Delay

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end

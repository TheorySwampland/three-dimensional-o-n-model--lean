module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Amplitude
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Information

public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! I-MMSE and the mixed precision derivative for two output blocks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter ProbabilityTheory
open StatisticalMechanics.FixedCenter.Five
open scoped Topology

namespace Precision

variable {Ω I J : Type} [MeasurableSpace Ω] [TopologicalSpace Ω] [CompactSpace Ω]
    [OpensMeasurableSpace Ω] [Fintype I] [Fintype J]
    {A : I → Ω → ℝ} {B : J → Ω → ℝ} {h k : ℝ}

def uncertainty (μ : ProbabilityMeasure Ω) (A : I → Ω → ℝ) (B : J → Ω → ℝ)
    (h k : ℝ) : ℝ := ∑ i, risk μ (two A B h k) (A i)

def improvement (μ : ProbabilityMeasure Ω) (A : I → Ω → ℝ) (B : J → Ω → ℝ)
    (h k : ℝ) : ℝ := uncertainty μ A B h 0 - uncertainty μ A B h k

theorem energy_derivative (μ : ProbabilityMeasure Ω)
    (hA : ∀ i, Continuous (A i)) (hB : ∀ j, Continuous (B j)) (hh : 0 < h) (k : ℝ) :
    HasDerivAt (fun r => energy μ (two A B r k)) (-(uncertainty μ A B h k) / 2) h := by
  have hu := (energy_left_derivative μ hA hB k (Real.sqrt h)).comp h
    (Real.hasDerivAt_sqrt hh.ne')
  have hp := Real.sqrt_pos.mpr hh
  change HasDerivAt (fun r => energy μ (two A B r k))
    (-(Real.sqrt h * uncertainty μ A B h k) * (1 / (2 * Real.sqrt h))) h at hu
  convert hu using 1
  field_simp

theorem uncertainty_derivative (μ : ProbabilityMeasure Ω)
    (hA : ∀ i, Continuous (A i)) (hB : ∀ j, Continuous (B j)) (h : ℝ) (hk : 0 < k) :
    HasDerivAt (fun t => uncertainty μ A B h t) (-total μ A B h k) k := by
  have hi (i : I) : HasDerivAt (fun t => risk μ (two A B h t) (A i))
      (-(∑ j, cross μ (two A B h k) (A i) (B j))) k := by
    have hu := (risk_right_derivative μ hA hB (hA i) h (Real.sqrt k)).comp k
      (Real.hasDerivAt_sqrt hk.ne')
    have hp := Real.sqrt_pos.mpr hk
    change HasDerivAt (fun t => risk μ (two A B h t) (A i))
      (-(2 * (Real.sqrt k * ∑ j, cross μ (two A B h k) (A i) (B j))) *
        (1 / (2 * Real.sqrt k))) k at hu
    convert hu using 1
    field_simp
  simpa only [uncertainty, total, Finset.sum_neg_distrib] using
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hi i)

theorem improvement_derivative (μ : ProbabilityMeasure Ω)
    (hA : ∀ i, Continuous (A i)) (hB : ∀ j, Continuous (B j)) (h : ℝ) (hk : 0 < k) :
    HasDerivAt (fun t => improvement μ A B h t) (total μ A B h k) k := by
  unfold improvement
  simpa only [neg_neg] using
    (uncertainty_derivative μ hA hB h hk).const_sub (uncertainty μ A B h 0)

theorem information_derivative (μ : ProbabilityMeasure Ω)
    (hA : ∀ i, Continuous (A i)) (hB : ∀ j, Continuous (B j)) (hh : 0 < h) (k : ℝ) :
    HasDerivAt (fun r => information μ A B r k) (improvement μ A B h k / 2) h := by
  simp_rw [fun r => information_eq μ hA hB r k]
  have hu := ((energy_derivative μ hA hB hh k).fun_sub
    (energy_derivative μ hA hB hh 0)).sub_const (energy μ (two A B 0 k))
  convert hu.add_const (energy μ (two A B 0 0)) using 1
  unfold improvement
  ring

theorem mixed (μ : ProbabilityMeasure Ω)
    (hA : ∀ i, Continuous (A i)) (hB : ∀ j, Continuous (B j))
    (hh : 0 < h) (hk : 0 < k) :
    HasDerivAt (fun t => deriv (fun r => information μ A B r t) h)
      (total μ A B h k / 2) k := by
  simp_rw [fun t => (information_derivative μ hA hB hh t).deriv]
  exact (improvement_derivative μ hA hB h hk).div_const 2

end Precision

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end

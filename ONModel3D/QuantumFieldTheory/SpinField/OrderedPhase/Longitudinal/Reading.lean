module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Block
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Centering
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A projection at the origin and its translates. For a compactly
supported probe the lattice variance is a finite double sum of
the centered correlations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Longitudinal

open Critical (RealTest)
open ProbabilityTheory Spectral
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState IsLocalL2)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}

def readSpin (e : Spin N) (σ : SpinConfiguration N) : ℝ := ⟪e.val,(σ 0).val⟫_ℝ

theorem readSpin_shift (e : Spin N) (x : Site) :
    readSpin e ∘ shift x = fun σ => ⟪e.val,(σ x).val⟫_ℝ := by
  ext σ
  simp only [Function.comp_apply,readSpin,shift,add_zero]

theorem continuous_readSpin (e : Spin N) : Continuous (readSpin e) :=
  continuous_const.inner (𝕜 := ℝ) (continuous_spin N 0)

theorem abs_readSpin_le (e : Spin N) (σ : SpinConfiguration N) : |readSpin e σ| ≤ 1 := by
  simpa only [readSpin,norm_eq_of_mem_sphere,one_mul] using abs_real_inner_le_norm e.val (σ 0).val

theorem isLocalL2_readSpin (ν : ProbabilityMeasure (SpinConfiguration N)) (e : Spin N) :
    IsLocalL2 ν.toMeasure (Metric.closedBall 0 (0 : ℕ)) (readSpin e) :=
  ⟨(continuous_readSpin e).measurable,
    (continuous_readSpin e).memLp_of_hasCompactSupport (.of_compactSpace _),
    fun _ _ h => congrArg (fun a : Spin N => ⟪e.val,a.val⟫_ℝ)
      (h 0 (Metric.mem_closedBall_self (by simp)))⟩

theorem corr_probe_eq_covariance (ht : IsTranslationInvariant ν) (e : Spin N) (x y : Site) :
    corr ν (probe ν e.val) (y-x) =
      covariance (fun σ => ⟪e.val,(σ x).val⟫_ℝ) (fun σ => ⟪e.val,(σ y).val⟫_ℝ) ν.toMeasure := by
  rw [← corr_shift ht,covariance]
  simp only [probe_apply,inner_sub_right,integral_inner (integrable_spin ν _),mean_spin_eq ht]

theorem windowCov_readSpin (hr : IsReflectionPositiveState ν.toMeasure) (e : Spin N) (r : ℕ) :
    windowCov ν.toMeasure r (readSpin e) (readSpin e) =
      (∑ x ∈ box r, ∑ y ∈ box r, corr ν (probe ν e.val) (y-x)) / (r : ℝ)^5 := by
  have h := isLocalL2_readSpin ν e
  rw [windowCov_eq hr h h]
  simp only [readSpin_shift,corr_probe_eq_covariance hr.stationary]

theorem sample_zero_outside {f : RealTest} {M : ℝ} (hM : ∀ y ∈ tsupport (⇑f), ‖y‖ ≤ M)
    (R : Scale) (x : Site) (hx : x ∉ box ⌈M * R.val⌉₊) : f (samplePoint R x) = 0 := by
  by_contra hn
  apply hx
  have hs := hM _ (subset_tsupport (⇑f) hn)
  apply (Pressure.box_mem_iff _ _).mpr
  intro i
  have h := (norm_le_pi_norm (samplePoint R x) i).trans hs
  rw [samplePoint,Real.norm_eq_abs,abs_div,abs_of_pos R.property,div_le_iff₀ R.property] at h
  exact_mod_cast abs_le.mp (h.trans (Nat.le_ceil _))

theorem integral_fluctuation_sq_box (ht : IsTranslationInvariant ν) (e : Spin N)
    (f : RealTest) {M : ℝ} (hM : ∀ y ∈ tsupport (⇑f), ‖y‖ ≤ M) (R : Scale) :
    (∫ σ, (fluctuation (magnetization ν) R σ (directionTest e.val f))^2 ∂ν.toMeasure) =
      (∑ x ∈ box ⌈M * R.val⌉₊, ∑ y ∈ box ⌈M * R.val⌉₊, f (samplePoint R x) *
        f (samplePoint R y) * corr ν (probe ν e.val) (y-x)) / R.val^5 := by
  have he (σ) : fluctuation (magnetization ν) R σ (directionTest e.val f) =
      R.val ^ (-(5:ℝ)/2) * ∑ x ∈ box ⌈M * R.val⌉₊, f (samplePoint R x) *
        probe ν e.val (σ x) := by
    rw [fluctuation_direction_eq_tsum,Finset.mul_sum]
    apply tsum_eq_sum
    intro x hx
    rw [sample_zero_outside hM R x hx,zero_mul,mul_zero]
  simp only [he,mul_pow,integral_const_mul]
  rw [integral_sq_sum_eq_corr ht _ _ (fun x => f (samplePoint R x)),
    ← Real.rpow_mul_natCast R.property.le,
    show -(5:ℝ)/2 * ((2:ℕ):ℝ) = -((5:ℕ):ℝ) by norm_num,
    Real.rpow_neg R.property.le,Real.rpow_natCast,inv_mul_eq_div]

end Longitudinal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end

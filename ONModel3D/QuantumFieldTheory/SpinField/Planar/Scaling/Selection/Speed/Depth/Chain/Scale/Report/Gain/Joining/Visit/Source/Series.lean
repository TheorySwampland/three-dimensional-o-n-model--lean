module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Generate
public import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! Positive exponential moments give local summability of the source and identify its coefficients with field moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Moment

open MeasureTheory Filter QFTInfra.Foundation
open Critical (RealTest componentTest)
open Critical.Interaction (Kernel)
open scoped Topology

variable {K : Kernel 2} {μ : FieldLaw 2} {n : ℕ}

open FormalMultilinearSeries ProbabilityTheory

theorem expansion (h : Reference.Generates (Reference.line (generate K)) μ)
    (f : SpinTest 2) :
    HasFPowerSeriesAt (Reference.line (generate K) f)
      (ofScalars ℝ fun n : ℕ => (n.factorial:ℝ)⁻¹ * diagonal K f n) 0 := by
  refine hasFPowerSeriesAt_iff.mpr ?_
  filter_upwards [h f] with t ht
  have hp : 0 < Reference.line (generate K) f t :=
    (mgf_pos (X := fun ω : Field 2 => ω f) (t := t) (μ := μ.toMeasure) ht.1).trans_eq ht.2
  simp only [coeff_ofScalars,smul_eq_mul,zero_add,line_eq]
  refine Summable.hasSum ?_
  by_contra he
  rw [line_eq,tsum_eq_zero_of_not_summable he] at hp
  exact lt_irrefl _ hp

theorem derivative (h : Reference.Generates (Reference.line (generate K)) μ)
    (f : SpinTest 2) (n : ℕ) :
    iteratedDeriv n (Reference.line (generate K) f) 0 = diagonal K f n := by
  have hs := expansion h f
  have hh := hs.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hs
  have he := congrFun (ofScalars_series_injective ℝ ℝ hh) n
  rw [inv_mul_eq_div] at he
  exact (div_left_inj₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))).mp he

theorem power (h : Reference.Generates (Reference.line (generate K)) μ)
    (f : SpinTest 2) (n : ℕ) :
    (∫ ω, (ω f)^n ∂μ.toMeasure) = diagonal K f n :=
  (h.moment f n).trans (derivative h f n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Moment
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Mask
import Mathlib.Tactic.Ring

/-! Polarize the Gaussian precision identity before averaging over
the initial record. Both predictions use the same output sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Flow

open Filter MeasureTheory StatisticalMechanics.FixedCenter.Five
open Stress.Fixed.Construction.Posterior.Precision
open scoped Topology

variable {Ω K : Type} [MeasurableSpace Ω] [Fintype K]
    [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω]
    {S : K → Ω → ℝ} {X Y Z : Ω → ℝ}

omit [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω] in
def remainder (μ : ProbabilityMeasure Ω) (S : K → Ω → ℝ) (X Y : Ω → ℝ) :=
  ∫ p, cov μ S X Y p ∂μ.toMeasure.prod (Heat.noise K)

omit [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω] in
def response (μ : ProbabilityMeasure Ω) (S : K → Ω → ℝ) (X Y Z : Ω → ℝ) :=
  ∫ p, cov μ S X Z p * cov μ S Y Z p ∂μ.toMeasure.prod (Heat.noise K)

private theorem cov_add (μ : ProbabilityMeasure Ω) (hS : ∀ i, Continuous (S i))
    (hx : Continuous X) (hy : Continuous Y) (hz : Continuous Z) (p : Sample Ω K) :
    cov μ S (X+Y) Z p = cov μ S X Z p + cov μ S Y Z p := by
  have hm := post_probability μ (fun i => (hS i).measurable) (report S p)
  let P := post μ S (report S p)
  have hi {A : Ω → ℝ} (ha : Continuous A) : Integrable A P :=
    ha.integrable_of_hasCompactSupport (.of_compactSpace _)
  change covariance P (X+Y) Z = covariance P X Z + covariance P Y Z
  simp only [covariance,Pi.add_apply,add_mul]
  rw [integral_add (hi (hx.fun_mul hz)) (hi (hy.fun_mul hz)),integral_add (hi hx) (hi hy)]
  ring

omit [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω] in
private theorem cov_symm (μ : ProbabilityMeasure Ω) (S : K → Ω → ℝ) (X Y : Ω → ℝ)
    (p : Sample Ω K) : cov μ S X Y p = cov μ S Y X p := by
  rw [cov,cov,mul_comm X Y,mul_comm (mean μ S X p)]

theorem split_risk (μ : ProbabilityMeasure Ω) (hS : ∀ i, Continuous (S i))
    (hx : Continuous X) (hy : Continuous Y) :
    remainder μ S X Y = (risk μ S (X+Y) - risk μ S X - risk μ S Y)/2 := by
  have he (p : Sample Ω K) :
      cov μ S (X+Y) (X+Y) p = cov μ S X X p + cov μ S Y Y p + 2 * cov μ S X Y p := by
    rw [cov_add μ hS hx hy (hx.add hy),cov_symm μ S X (X+Y),cov_symm μ S Y (X+Y),
      cov_add μ hS hx hy hx,cov_add μ hS hx hy hy,cov_symm μ S Y X]
    ring
  unfold remainder risk
  have hu := integrable_cov μ hS hx hx
  have hv := integrable_cov μ hS hy hy
  have hw := integrable_cov μ hS hx hy
  simp_rw [he]
  erw [integral_add (hu.add hv) (hw.const_mul 2),integral_add hu hv,integral_const_mul]
  ring

theorem split_cross (μ : ProbabilityMeasure Ω) (hS : ∀ i, Continuous (S i))
    (hx : Continuous X) (hy : Continuous Y) (hz : Continuous Z) :
    response μ S X Y Z = (cross μ S (X+Y) Z - cross μ S X Z - cross μ S Y Z)/2 := by
  have he (p : Sample Ω K) :
      cov μ S (X+Y) Z p ^ 2 = cov μ S X Z p ^ 2 + cov μ S Y Z p ^ 2 +
        2 * (cov μ S X Z p * cov μ S Y Z p) := by
    rw [cov_add μ hS hx hy hz]
    ring
  have hu : Integrable (fun p => cov μ S X Z p ^ 2) (μ.toMeasure.prod (Heat.noise K)) := by
    simpa only [sq] using integrable_cov_product μ hS hx hz hz
  have hv : Integrable (fun p => cov μ S Y Z p ^ 2) (μ.toMeasure.prod (Heat.noise K)) := by
    simpa only [sq] using integrable_cov_product μ hS hy hz hz
  have hw : Integrable (fun p => cov μ S X Z p * cov μ S Y Z p)
      (μ.toMeasure.prod (Heat.noise K)) := by
    simp_rw [cov_symm μ S X Z,cov_symm μ S Y Z]
    exact integrable_cov_product μ hS hz hx hy
  unfold response cross
  simp_rw [he]
  erw [integral_add (hu.add hv) (hw.const_mul 2),integral_add hu hv,integral_const_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Flow
end

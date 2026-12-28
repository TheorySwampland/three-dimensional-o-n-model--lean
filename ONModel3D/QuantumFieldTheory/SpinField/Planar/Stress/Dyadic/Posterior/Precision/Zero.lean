module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Bayes

/-! Observation values in channels with identically zero signal do not affect the posterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter ProbabilityTheory
open StatisticalMechanics.FixedCenter.Five
open scoped Topology

namespace Precision

variable {Ω K : Type} [MeasurableSpace Ω] [Fintype K]
    {μ : ProbabilityMeasure Ω} {S V : K → Ω → ℝ} {X Y : Ω → ℝ}

theorem post_eq_zero (μ : ProbabilityMeasure Ω) (S : K → Ω → ℝ) (y z : K → ℝ)
    (h : ∀ i, y i = z i ∨ S i = 0) :
    post μ S y = post μ S z := by
  let c := Real.exp (-(∑ i, (y i ^ 2 - z i ^ 2)) / 2)
  have hc : c ≠ 0 := (Real.exp_pos _).ne'
  have he (x : Ω) (i : K) :
      (y i - S i x) ^ 2 = (y i ^ 2 - z i ^ 2) + (z i - S i x) ^ 2 := by
    rcases h i with hy | hs
    · rw [hy, sub_self, zero_add]
    · rw [hs, Pi.zero_apply, sub_zero, sub_zero, sub_add_cancel]
  have hp (x : Ω) : Heat.pdf 1 (signal S x) y = c * Heat.pdf 1 (signal S x) z := by
    rw [pdf_eq, pdf_eq, mul_left_comm c]
    apply congrArg (normalizer K * ·)
    unfold likelihood c
    simp_rw [he x, Finset.sum_add_distrib]
    rw [← Real.exp_add]
    congr 1
    ring
  unfold post Heat.post
  have hd : Heat.density μ.toMeasure (signal S) 1 y =
      c * Heat.density μ.toMeasure (signal S) 1 z := by
    simp only [Heat.density, hp, integral_const_mul]
  simp only [hp, hd, mul_div_mul_left _ _ hc]

end Precision

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end

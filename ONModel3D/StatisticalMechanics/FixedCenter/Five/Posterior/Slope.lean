module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Convolution
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! The logarithmic slope of a posterior density in `centerstep/heat.md` (4).
Differentiating the likelihood in the unobserved coordinate gives the negative
of its derivative in the reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open MeasureTheory ProbabilityTheory Set Function

private theorem hasDerivAt_gaussian (σ z x : ℝ) :
    HasDerivAt (fun t => gaussianPDFReal t (σ ^ 2).toNNReal z)
      (gaussianPDFReal x (σ ^ 2).toNNReal z * (-(x-z) / σ ^ 2)) x := by
  unfold gaussianPDFReal
  simp only [Real.coe_toNNReal _ (sq_nonneg σ)]
  have h := (((((hasDerivAt_id' x).const_sub z).pow 2).neg.div_const
    (2 * σ ^ 2)).exp).const_mul (√(2 * Real.pi * σ ^ 2))⁻¹
  exact h.congr_deriv (by simp only [Pi.neg_apply, Pi.pow_apply]; ring)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ℝ} {p : (ι → ℝ) → ℝ}
  {S : (ι → ℝ) → ι → ℝ}

theorem hasDerivAt_pdf_source (σ : ℝ) (x z : ι → ℝ) (i : ι) :
    HasDerivAt (fun t => pdf σ (update x i t) z)
      (pdf σ x z * (-(x i - z i) / σ ^ 2)) (x i) := by
  let C := ∏ j ∈ Finset.univ.erase i, gaussianPDFReal (x j) (σ ^ 2).toNNReal (z j)
  have he (t : ℝ) : pdf σ (update x i t) z =
      C * gaussianPDFReal t (σ ^ 2).toNNReal (z i) := by
    rw [pdf, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), update_self]
    exact congrArg (· * _) (Finset.prod_congr rfl fun j hj => by
      rw [update_of_ne (Finset.ne_of_mem_erase hj)])
  have hc := he (x i)
  rw [update_eq_self] at hc
  simp only [he, hc, mul_assoc]
  exact (hasDerivAt_gaussian σ (z i) (x i)).const_mul C

/-- Coordinate slopes after conditioning on a reading `z`. -/
def postSlope (S : (ι → ℝ) → ι → ℝ) (σ : ℝ) (z x : ι → ℝ) : ι → ℝ :=
  fun i => S x i - (x i - z i) / σ ^ 2

theorem logSlope_post (hs : LogSlope d p S) (μ : Measure (ι → ℝ)) (σ : ℝ) (z : ι → ℝ) :
    LogSlope d (postDensity p μ σ z) (postSlope S σ z) where
  cont := by
    have hc : Continuous fun x : ι → ℝ => fun i => (x i - z i) / σ ^ 2 := by fun_prop
    exact hs.cont.sub hc.continuousOn
  deriv x hx i := by
    have h := (hs.deriv x hx i).fun_mul (((hasDerivAt_pdf_source σ x z i).div_const
      (density μ id σ z)).hasDerivWithinAt)
    exact h.congr_deriv (by simp only [update_eq_self, postDensity, postSlope]; ring)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end

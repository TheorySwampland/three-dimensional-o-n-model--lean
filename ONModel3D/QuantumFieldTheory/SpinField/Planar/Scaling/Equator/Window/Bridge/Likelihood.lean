module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Channel

/-! The radial Gaussian likelihood keeps the quadratic cost of the
full-strength signal. At unit radii it is the true density. Inside
the unit cube it has total mass at most one. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

noncomputable section

open NonGaussian.Bridge.Prediction
open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open scoped Topology ComplexConjugate ENNReal
variable {I K L : Type} [Fintype K] [Fintype L]
open ProbabilityTheory

theorem shifted_pdf (x y : K → ℝ) :
    Heat.pdf 1 x y = Heat.pdf 1 0 y *
      Real.exp ((∑ k, y k * x k) - (∑ k, x k^2) / 2) := by
  have he (a b : ℝ) : gaussianPDFReal a 1 b =
      gaussianPDFReal 0 1 b * Real.exp (b*a - a^2/2) := by
    simp only [gaussianPDFReal,NNReal.coe_one,sub_zero]
    rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
    ring_nf
  simp only [Heat.pdf,one_pow,Real.toNNReal_one,Pi.zero_apply]
  rw [Finset.sum_div,← Finset.sum_sub_distrib,Real.exp_sum,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => he _ _

theorem total_pdf (x : K → ℝ) :
    (∫⁻ y, ENNReal.ofReal (Heat.pdf 1 x y)) = 1 := by
  have he := congrArg (fun μ : Measure (K → ℝ) => μ Set.univ) (Heat.noise_density one_pos x)
  have hc : Measurable (fun y : K → ℝ => x + (1:ℝ) • y) := by fun_prop
  simpa only [Measure.map_apply hc MeasurableSet.univ, Set.preimage_univ, measure_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using he.symm

namespace Channel
variable (A : Channel I K)

def pairing (y : K → ℝ) (q : I → ℝ) (σ : I → Spin 2) :=
  ∑ k, y k * A.radial q σ k

def likelihood (y : K → ℝ) (q : I → ℝ) (σ : I → Spin 2) :=
  Heat.pdf 1 0 y * Real.exp (A.pairing y q σ - A.energy / 2)

theorem likelihood_cont : Continuous (fun u : (K → ℝ) × (I → ℝ) × (I → Spin 2) =>
    A.likelihood u.1 u.2.1 u.2.2) := by
  refine ((Heat.continuous_pdf 1).comp (continuous_const.prodMk continuous_fst)).mul ?_
  unfold pairing radial signal coord
  fun_prop

theorem likelihood_pos (y : K → ℝ) (q : I → ℝ) (σ : I → Spin 2) :
    0 < A.likelihood y q σ := mul_pos (Heat.pdf_pos one_pos _ _) (Real.exp_pos _)

theorem likelihood_one (y : K → ℝ) (σ : I → Spin 2) :
    A.likelihood y 1 σ = Heat.pdf 1 (A.signal σ) y := by
  rw [shifted_pdf, likelihood, pairing, radial_one, ← A.square σ]
  rfl

theorem likelihood_total {q : I → ℝ} (hq : 0 ≤ q) (ht : q ≤ 1) (σ : I → Spin 2) :
    (∫⁻ y, ENNReal.ofReal (A.likelihood y q σ)) ≤ 1 := by
  refine le_trans ?_ (total_pdf (A.radial q σ)).le
  refine lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
  rw [shifted_pdf]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (sub_le_sub_left (div_le_div_of_nonneg_right (A.radial_le hq ht σ) zero_le_two) _))
    (Heat.pdf_nonneg _ _ _)

end Channel

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Independent real parameters with two-sided exponential densities. A translation
of the parameters changes the law by a bounded factor, and one parameter has an
exponential moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Random

open MeasureTheory

variable {ι : Type*} [Fintype ι] {s : ι → ℝ}

/-- The two-sided exponential density of width `s`. -/
def peak (s t : ℝ) : ℝ := Real.exp (-(|t| / s)) / (2 * s)

/-- The density of independent parameters with widths `s`. -/
def density (s : ι → ℝ) (ξ : ι → ℝ) : ℝ := ∏ a, peak (s a) (ξ a)

/-- The law of independent parameters with widths `s`. -/
def noise (s : ι → ℝ) : Measure (ι → ℝ) := volume.withDensity fun ξ => ENNReal.ofReal (density s ξ)

theorem peak_nonneg {s : ℝ} (hs : 0 < s) (t : ℝ) : 0 ≤ peak s t := by unfold peak; positivity

theorem density_nonneg (hs : ∀ a, 0 < s a) (ξ : ι → ℝ) : 0 ≤ density s ξ :=
  Finset.prod_nonneg fun a _ => peak_nonneg (hs a) _

theorem continuous_peak (s : ℝ) : Continuous (peak s) := by unfold peak; fun_prop

theorem continuous_density (s : ι → ℝ) : Continuous (density s) :=
  continuous_finsetProd _ fun a _ => (continuous_peak (s a)).comp (continuous_apply a)

theorem integral_exp_abs {c : ℝ} (hc : 0 < c) : ∫ t : ℝ, Real.exp (-(c * |t|)) = 2 / c := by
  have h := integral_comp_abs (f := fun x => Real.exp (-(c * x)))
  have h1 := integral_exp_mul_Ioi (neg_neg_of_pos hc) 0
  simp only [neg_mul, mul_zero, Real.exp_zero] at h1
  rw [h, h1]
  field_simp

theorem integral_peak {s : ℝ} (hs : 0 < s) : ∫ t, peak s t = 1 := by
  have h (t : ℝ) : peak s t = Real.exp (-(s⁻¹ * |t|)) / (2 * s) := by
    rw [peak, div_eq_inv_mul |t|]
  simp only [h]
  rw [integral_div, integral_exp_abs (inv_pos.mpr hs)]
  field_simp

theorem integral_peak_exp {s : ℝ} (hs : 0 < s) :
    ∫ t, peak s t * Real.exp (|t| / (2 * s)) = 2 := by
  have h (t : ℝ) : peak s t * Real.exp (|t| / (2 * s)) =
      Real.exp (-((2 * s)⁻¹ * |t|)) / (2 * s) := by
    rw [peak, div_mul_eq_mul_div, ← Real.exp_add]
    congr 2
    field_simp
    ring
  simp only [h]
  rw [integral_div, integral_exp_abs (by positivity)]
  field_simp

theorem integral_noise (hs : ∀ a, 0 < s a) (g : (ι → ℝ) → ℝ) :
    ∫ ξ, g ξ ∂noise s = ∫ ξ, density s ξ * g ξ := by
  rw [noise, integral_withDensity_eq_integral_toReal_smul
    (continuous_density s).measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (density_nonneg hs _), smul_eq_mul]

theorem integral_density (hs : ∀ a, 0 < s a) : ∫ ξ, density s ξ = 1 := by
  simp only [density]
  rw [integral_fintype_prod_volume_eq_prod fun a => peak (s a)]
  simp only [integral_peak (hs _), Finset.prod_const_one]

theorem integrable_density (hs : ∀ a, 0 < s a) : Integrable (density s) := by
  by_contra h
  exact one_ne_zero ((integral_density hs).symm.trans (integral_undef h))

theorem isProbabilityMeasure_noise (hs : ∀ a, 0 < s a) : IsProbabilityMeasure (noise s) where
  measure_univ := by
    rw [noise, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_density hs)
        (ae_of_all _ (density_nonneg hs)), integral_density hs, ENNReal.ofReal_one]

/-- The exponential moment of one parameter. -/
theorem integral_exp_noise (hs : ∀ a, 0 < s a) (a : ι) :
    ∫ ξ, Real.exp (|ξ a| / (2 * s a)) ∂noise s = 2 := by
  classical
  let f (b : ι) (t : ℝ) : ℝ := peak (s b) t * if b = a then Real.exp (|t| / (2 * s b)) else 1
  have h (ξ : ι → ℝ) : density s ξ * Real.exp (|ξ a| / (2 * s a)) = ∏ b, f b (ξ b) := by
    simp only [f, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true, density]
  have h1 (b : ι) : ∫ t, f b t = if b = a then 2 else 1 := by
    by_cases hb : b = a
    · simp only [f, hb, ite_true, integral_peak_exp (hs a)]
    · simp only [f, hb, ite_false, mul_one, integral_peak (hs b)]
  rw [integral_noise hs]
  simp only [h]
  rw [integral_fintype_prod_volume_eq_prod f]
  simp only [h1, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

theorem integrable_exp_noise (hs : ∀ a, 0 < s a) (a : ι) :
    Integrable (fun ξ : ι → ℝ => Real.exp (|ξ a| / (2 * s a))) (noise s) := by
  by_contra h
  exact two_ne_zero ((integral_exp_noise hs a).symm.trans (integral_undef h))

theorem density_sub_le (hs : ∀ a, 0 < s a) (ξ v : ι → ℝ) :
    density s (ξ - v) ≤ Real.exp (∑ a, |v a| / s a) * density s ξ := by
  rw [Real.exp_sum, density, density, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun a _ => peak_nonneg (hs a) _) fun a _ => ?_
  have h := hs a
  rw [peak, peak, ← mul_div_assoc, ← Real.exp_add]
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [← sub_eq_add_neg, ← sub_div, ← neg_div]
  refine div_le_div_of_nonneg_right ?_ h.le
  have := abs_sub_abs_le_abs_sub (ξ a) (v a)
  rw [Pi.sub_apply]
  linarith only [this]

theorem integrable_of_bounded {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsFiniteMeasure μ]
    {g : A → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ ξ, |g ξ| ≤ B) : Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable B (ae_of_all _ hB)

/-- A translation of the parameters costs a bounded factor. -/
theorem integral_shift_le (hs : ∀ a, 0 < s a) {g : (ι → ℝ) → ℝ} (hg : Measurable g)
    (h0 : ∀ ξ, 0 ≤ g ξ) {B : ℝ} (hB : ∀ ξ, |g ξ| ≤ B) (v : ι → ℝ) :
    ∫ ξ, g (ξ + v) ∂noise s ≤ Real.exp (∑ a, |v a| / s a) * ∫ ξ, g ξ ∂noise s := by
  rw [integral_noise hs, integral_noise hs, ← integral_const_mul]
  have h1 := integral_add_right_eq_self (μ := volume) (fun ξ => density s (ξ - v) * g ξ) v
  simp only [add_sub_cancel_right] at h1
  rw [h1]
  have hi (k : (ι → ℝ) → ℝ) (hk : Integrable k) : Integrable fun ξ => k ξ * g ξ :=
    hk.mul_bdd (c := B) hg.aestronglyMeasurable (ae_of_all _ hB)
  refine integral_mono (hi _ ((integrable_density hs).comp_sub_right v))
    ((hi _ (integrable_density hs)).const_mul _) fun ξ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (density_sub_le hs ξ v) (h0 ξ)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Random
end

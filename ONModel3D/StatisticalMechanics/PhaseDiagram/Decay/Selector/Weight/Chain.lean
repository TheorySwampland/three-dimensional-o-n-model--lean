module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Weight.Uniform
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! The law `t e ^ (-t)` of the chain, non-gaussianity/plateau/tube.md. The mean of a polynomial
is the sum of its coefficients with the numbers of orders of one more copy, and the mean of
`1 / (t + κ)` tends to one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Weight

open Finset MeasureTheory Polynomial Set

/-- The mean of a polynomial in the time of the chain. -/
def orders (P : ℝ[X]) : ℝ := P.sum fun e a => a * (e + 1).factorial

/-- The law of the time of the chain. -/
def law : Measure ℝ := (volume.restrict (Ioi 0)).withDensity fun t => ENNReal.ofReal (t * Real.exp (-t))

theorem integrable_law_iff {f : ℝ → ℝ} :
    Integrable f law ↔ IntegrableOn (fun t => t * Real.exp (-t) * f t) (Ioi 0) := by
  have h : Measurable fun t : ℝ => (t * Real.exp (-t)).toNNReal := by fun_prop
  have h1 := integrable_withDensity_iff_integrable_smul (μ := volume.restrict (Ioi (0:ℝ))) (E := ℝ)
    h (g := f)
  rw [law]
  refine h1.trans (integrable_congr ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have h2 : 0 ≤ t * Real.exp (-t) := mul_nonneg (le_of_lt ht) (Real.exp_pos _).le
  rw [NNReal.smul_def, Real.coe_toNNReal _ h2, smul_eq_mul]

theorem integral_law (f : ℝ → ℝ) : ∫ t, f t ∂law = ∫ t in Ioi 0, t * Real.exp (-t) * f t := by
  have h : Measurable fun t : ℝ => (t * Real.exp (-t)).toNNReal := by fun_prop
  have h1 := integral_withDensity_eq_integral_smul (μ := volume.restrict (Ioi (0:ℝ))) h f
  rw [law]
  refine h1.trans (integral_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have h2 : 0 ≤ t * Real.exp (-t) := mul_nonneg (le_of_lt ht) (Real.exp_pos _).le
  rw [NNReal.smul_def, Real.coe_toNNReal _ h2, smul_eq_mul]

theorem moment (p : ℕ) : Integrable (fun t => t ^ p) law ∧ ∫ t, t ^ p ∂law = (p + 1).factorial := by
  have hs : (0 : ℝ) < (p + 1 : ℕ) + 1 := by positivity
  have h1 := Real.GammaIntegral_convergent hs
  have h2 := Real.Gamma_eq_integral hs
  rw [Real.Gamma_nat_eq_factorial] at h2
  have h3 : ∀ t ∈ Ioi (0 : ℝ), Real.exp (-t) * t ^ (((p + 1 : ℕ) : ℝ) + 1 - 1) =
      t * Real.exp (-t) * t ^ p := fun t _ => by
    rw [add_sub_cancel_right, Real.rpow_natCast, pow_succ]
    ring
  refine ⟨integrable_law_iff.mpr (h1.congr_fun h3 measurableSet_Ioi), ?_⟩
  rw [integral_law, h2]
  exact (setIntegral_congr_fun measurableSet_Ioi h3).symm

theorem growth_law {B : ℝ} (hB : 2 ≤ B) (J : ℕ) : Growth B J law := by
  refine ⟨?_, fun p _ => (moment p).1, fun p _ => ?_⟩
  · refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using le_of_lt ht
  · rw [(moment p).2, Nat.factorial_succ]
    have h1 : ((p + 1 : ℕ) : ℝ) ≤ 2 ^ (p + 1) := by exact_mod_cast (Nat.lt_two_pow_self).le
    have h2 : (1 : ℝ) ≤ p.factorial := by exact_mod_cast p.factorial_pos
    have h3 : (2 : ℝ) ^ (p + 1) ≤ B ^ (p + 1) := pow_le_pow_left₀ zero_le_two hB _
    push_cast at h1 ⊢
    calc ((p : ℝ) + 1) * p.factorial ≤ B ^ (p + 1) * p.factorial := by gcongr; linarith
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith

theorem integral_polynomial (P : ℝ[X]) : Integrable (fun t => P.eval t) law ∧
    ∫ t, P.eval t ∂law = orders P := by
  have h : (fun t => P.eval t) = fun t => ∑ e ∈ P.support, P.coeff e * t ^ e := by
    funext t
    rw [eval_eq_sum, Polynomial.sum]
  rw [h]
  refine ⟨integrable_finsetSum _ fun e _ => (moment e).1.const_mul _, ?_⟩
  rw [integral_finsetSum _ fun e _ => (moment e).1.const_mul _, orders, Polynomial.sum]
  exact sum_congr rfl fun e _ => by rw [integral_const_mul, (moment e).2]

/-- The mean of the weight. -/
def level (κ : ℝ) : ℝ := ∫ t, (t + κ)⁻¹ ∂law

theorem weight_integrable {κ : ℝ} (hκ : 0 < κ) : Integrable (fun t => (t + κ)⁻¹) law := by
  have h0 := (moment 0).1
  simp only [pow_zero] at h0
  refine (h0.const_mul κ⁻¹).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [(growth_law le_rfl 0).half] with t ht
  rw [Real.norm_of_nonneg (by positivity), mul_one]
  exact inv_anti₀ hκ (by linarith)

/-- The mean of the weight is close to one. -/
theorem level_bounds {κ : ℝ} (hκ : 0 < κ) : 1 - 2 * √κ ≤ level κ ∧ level κ ≤ 1 := by
  have h1 : ∫ t in Ioi (0 : ℝ), Real.exp (-t) = 1 := integral_exp_neg_Ioi_zero
  have hi : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi 0) := integrableOn_exp_neg_Ioi 0
  have hw := integrable_law_iff.mp (weight_integrable hκ)
  have hs := Real.sqrt_pos.mpr hκ
  rw [level, integral_law]
  constructor
  · have h2 : 1 - ∫ t in Ioi (0 : ℝ), t * Real.exp (-t) * (t + κ)⁻¹ =
        ∫ t in Ioi (0 : ℝ), Real.exp (-t) - t * Real.exp (-t) * (t + κ)⁻¹ := by
      rw [integral_sub hi hw, h1]
    have h3 : ∫ t in Ioi (0 : ℝ), Real.exp (-t) - t * Real.exp (-t) * (t + κ)⁻¹ ≤
        ∫ t in Ioi (0 : ℝ), √κ * Real.exp (-t) + (Ioc 0 √κ).indicator (fun _ => 1) t := by
      have hj : IntegrableOn ((Ioc 0 √κ).indicator fun _ => (1 : ℝ)) (Ioi 0) :=
        ((integrable_indicator_iff measurableSet_Ioc).mpr
          (integrableOn_const (by simp))).integrableOn
      refine setIntegral_mono_on (hi.sub hw) ((hi.const_mul _).add hj) measurableSet_Ioi
        fun t ht => ?_
      have ht : 0 < t := ht
      have h4 : Real.exp (-t) - t * Real.exp (-t) * (t + κ)⁻¹ = κ / (t + κ) * Real.exp (-t) := by
        field_simp
        ring
      rw [h4]
      have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have he0 := Real.exp_pos (-t)
      have hk : κ / (t + κ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      by_cases h5 : t ≤ √κ
      · rw [indicator_of_mem (show t ∈ Ioc 0 √κ from ⟨ht, h5⟩)]
        have : κ / (t + κ) * Real.exp (-t) ≤ 1 := by nlinarith [mul_le_mul hk he he0.le zero_le_one]
        have : 0 ≤ √κ * Real.exp (-t) := by positivity
        linarith
      · rw [indicator_of_notMem (show t ∉ Ioc 0 √κ from fun h => h5 h.2), add_zero]
        refine mul_le_mul_of_nonneg_right ?_ he0.le
        rw [div_le_iff₀ (by positivity)]
        have := Real.mul_self_sqrt hκ.le
        nlinarith [not_le.mp h5]
    have h6 : ∫ t in Ioi (0 : ℝ), √κ * Real.exp (-t) + (Ioc 0 √κ).indicator (fun _ => 1) t =
        2 * √κ := by
      have hj : IntegrableOn ((Ioc 0 √κ).indicator fun _ => (1 : ℝ)) (Ioi 0) :=
        ((integrable_indicator_iff measurableSet_Ioc).mpr
          (integrableOn_const (by simp))).integrableOn
      rw [integral_add (hi.const_mul _) hj, integral_const_mul, h1,
        setIntegral_indicator measurableSet_Ioc,
        inter_eq_self_of_subset_right fun t (ht : t ∈ Ioc 0 √κ) => ht.1]
      simp [hs.le]
      ring
    linarith
  · rw [← h1]
    refine setIntegral_mono_on hw hi measurableSet_Ioi fun t ht => ?_
    have ht : 0 < t := ht
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith [Real.exp_pos (-t)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Weight
end

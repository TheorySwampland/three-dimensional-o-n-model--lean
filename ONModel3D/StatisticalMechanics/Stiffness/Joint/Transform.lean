module

public import ONModel3D.StatisticalMechanics.Stiffness.Statement
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! Real probability laws whose moments converge to those of a centered Gaussian law,
with bounded exponential moments, have convergent exponential means at every complex
argument. The Taylor remainder is uniformly small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal

/-- The Taylor remainder of the exponential function at a nonnegative argument. -/
theorem exp_sub_sum_le {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    Real.exp a - ∑ k ∈ Finset.range n, a^k / k.factorial ≤ (1/2)^n * Real.exp (2*a) := by
  have hs (b : ℝ) : HasSum (fun k : ℕ => b^k / k.factorial) (Real.exp b) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp b
  have h1 := (hs a).summable.sum_add_tsum_nat_add n
  rw [(hs a).tsum_eq] at h1
  have h2 := (hs (2*a)).summable
  have h3 : ∑' k : ℕ, a^(k+n) / (k+n).factorial ≤
      ∑' k : ℕ, (1/2)^n * ((2*a)^(k+n) / (k+n).factorial) := by
    refine ((summable_nat_add_iff n).mpr (hs a).summable).tsum_le_tsum (fun k => ?_)
      (((summable_nat_add_iff n).mpr h2).mul_left _)
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have h4 : (1/2 : ℝ)^n * (2*a)^(k+n) = 2^k * a^(k+n) := by
      rw [mul_pow, pow_add 2 k n, one_div, inv_pow]
      field_simp
    rw [h4]
    exact le_mul_of_one_le_left (pow_nonneg ha _) (one_le_pow₀ one_le_two)
  rw [tsum_mul_left] at h3
  have h5 : ∑' k : ℕ, (2*a)^(k+n) / (k+n).factorial ≤ Real.exp (2*a) := by
    rw [← (hs (2*a)).tsum_eq, ← h2.sum_add_tsum_nat_add n]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun k _ => by positivity)
  have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : (0:ℝ) ≤ (1/2)^n)
  linarith only [h1, h3, h6]

theorem integrable_pow_of_exp {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (h : Integrable (fun x : ℝ => Real.exp (1 * |x|)) ρ) (n : ℕ) : Integrable (fun x => x^n) ρ := by
  refine (h.const_mul (n.factorial : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  have h1 := Real.pow_div_factorial_le_exp _ (abs_nonneg x) n
  rw [div_le_iff₀ (by positivity)] at h1
  rw [norm_pow, Real.norm_eq_abs, one_mul, mul_comm]
  exact h1

/-- The exponential mean of one law, expanded to order `n`. -/
theorem norm_transform_sub_le {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {C : ℝ} (z : ℂ)
    (h1 : Integrable (fun x : ℝ => Real.exp (1 * |x|)) ρ)
    (h2 : Integrable (fun x : ℝ => Real.exp (2 * ‖z‖ * |x|)) ρ)
    (hC : (∫ x, Real.exp (2 * ‖z‖ * |x|) ∂ρ) ≤ C) (n : ℕ) :
    ‖(∫ x : ℝ, Complex.exp (z * x) ∂ρ) -
      ∑ k ∈ Finset.range n, z^k / k.factorial * ((∫ x : ℝ, x^k ∂ρ : ℝ) : ℂ)‖ ≤ (1/2)^n * C := by
  have hi : Integrable (fun x : ℝ => Complex.exp (z * x)) ρ := by
    refine h2.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    nlinarith only [mul_nonneg (norm_nonneg z) (abs_nonneg x)]
  have hk (k : ℕ) : Integrable (fun x : ℝ => (z * x)^k / k.factorial) ρ := by
    have h3 := ((integrable_pow_of_exp h1 k).ofReal (𝕜 := ℂ)).const_mul (z^k / k.factorial)
    refine h3.congr (ae_of_all _ fun x => ?_)
    change z^k / k.factorial * ((x^k : ℝ) : ℂ) = (z * x)^k / k.factorial
    rw [Complex.ofReal_pow, mul_pow]
    ring
  have he (k : ℕ) : z^k / k.factorial * ((∫ x : ℝ, x^k ∂ρ : ℝ) : ℂ) =
      ∫ x : ℝ, (z * x)^k / k.factorial ∂ρ := by
    rw [← integral_complex_ofReal, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change z^k / k.factorial * ((x^k : ℝ) : ℂ) = (z * x)^k / k.factorial
    rw [Complex.ofReal_pow, mul_pow]
    ring
  simp only [he]
  rw [← integral_finsetSum _ fun k _ => hk k, ← integral_sub hi (integrable_finsetSum _ fun k _ => hk k)]
  refine (norm_integral_le_of_norm_le (h2.const_mul ((1/2)^n)) (ae_of_all _ fun x => ?_)).trans ?_
  · refine (Complex.norm_exp_sub_sum_le_exp_norm_sub_sum _ _).trans
      ((exp_sub_sum_le (norm_nonneg _) n).trans_eq ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hC (by positivity)

theorem integrable_exp_abs_gaussian (v : ℝ≥0) (s : ℝ) :
    Integrable (fun x : ℝ => Real.exp (s * |x|)) (gaussianReal 0 v) := by
  refine ((integrable_exp_mul_gaussianReal s).add (integrable_exp_mul_gaussianReal (-s))).mono'
    (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  change _ ≤ Real.exp (s * x) + Real.exp (-s * x)
  rcases abs_choice x with h | h <;> rw [h]
  · exact le_add_of_nonneg_right (Real.exp_nonneg _)
  · rw [mul_neg, ← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_nonneg _)

/-- Convergence of moments and bounds on exponential moments give convergence of all
exponential means to those of the Gaussian law. -/
theorem tendsto_transform {ι : Type} {l : Filter ι} {ρ : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (ρ i)] {v : ℝ≥0}
    (hm : ∀ n : ℕ, Tendsto (fun i => ∫ x, x^n ∂ρ i) l (𝓝 (∫ x, x^n ∂gaussianReal 0 v)))
    (hi : ∀ i (s : ℝ), Integrable (fun x : ℝ => Real.exp (s * |x|)) (ρ i))
    (he : ∀ s : ℝ, ∃ C, ∀ᶠ i in l, (∫ x, Real.exp (s * |x|) ∂ρ i) ≤ C) (z : ℂ) :
    Tendsto (fun i => ∫ x : ℝ, Complex.exp (z * x) ∂ρ i) l (𝓝 (Complex.exp (v * z^2 / 2))) := by
  have hg : (∫ x : ℝ, Complex.exp (z * x) ∂gaussianReal 0 v) = Complex.exp (v * z^2 / 2) := by
    have h := complexMGF_gaussianReal (X := id) (μ := 0) (v := v) (p := gaussianReal 0 v)
      HasLaw.id z
    simpa only [complexMGF, id_eq, Complex.ofReal_zero, mul_zero, zero_add] using h
  rw [← hg, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨C, hC⟩ := he (2 * ‖z‖)
  let D := max C (∫ x, Real.exp (2 * ‖z‖ * |x|) ∂gaussianReal 0 v)
  have hh : Tendsto (fun n : ℕ => (1/2 : ℝ)^n * D) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const D
  obtain ⟨n, hn⟩ := (hh.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))).exists
  let P (ρ : Measure ℝ) : ℂ :=
    ∑ k ∈ Finset.range n, z^k / k.factorial * ((∫ x : ℝ, x^k ∂ρ : ℝ) : ℂ)
  have hP : Tendsto (fun i => P (ρ i)) l (𝓝 (P (gaussianReal 0 v))) :=
    tendsto_finsetSum _ fun k _ => ((Complex.continuous_ofReal.tendsto _).comp (hm k)).const_mul _
  filter_upwards [hC, Metric.tendsto_nhds.mp hP (ε / 3) (by positivity)] with i h1 h2
  have h3 := norm_transform_sub_le (C := D) z (hi i 1) (hi i _) (h1.trans (le_max_left C _)) n
  have h4 := norm_transform_sub_le (C := D) z (integrable_exp_abs_gaussian v 1)
    (integrable_exp_abs_gaussian v _) (le_max_right C _) n
  rw [dist_eq_norm] at h2 ⊢
  have h5 : (∫ x : ℝ, Complex.exp (z * x) ∂ρ i) - ∫ x : ℝ, Complex.exp (z * x) ∂gaussianReal 0 v =
      ((∫ x : ℝ, Complex.exp (z * x) ∂ρ i) - P (ρ i)) + (P (ρ i) - P (gaussianReal 0 v)) -
        ((∫ x : ℝ, Complex.exp (z * x) ∂gaussianReal 0 v) - P (gaussianReal 0 v)) := by ring
  rw [h5]
  refine (norm_sub_le _ _).trans_lt ((add_le_add (norm_add_le _ _) le_rfl).trans_lt ?_)
  linarith only [h2, h3, h4, hn]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end

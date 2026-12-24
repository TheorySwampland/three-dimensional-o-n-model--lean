module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The Hölder inequality for a finite sum of expectations, with extended
nonnegative values. A random weight with bounds on a high moment costs an
arbitrarily small power of the mean, and an infinite sum of random terms is
bounded by the sum of its norms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell

open MeasureTheory
open scoped ENNReal

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Two fractional powers with exponents of sum one, for a sum over a countable family. -/
theorem tsum_split (f g : ι → ℝ≥0∞) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 1) :
    ∑' i, f i ^ a * g i ^ b ≤ (∑' i, f i) ^ a * (∑' i, g i) ^ b := by
  let _ : MeasurableSpace ι := ⊤
  have h1 := ENNReal.lintegral_mul_norm_pow_le (μ := Measure.count) (f := f) (g := g)
    measurable_from_top.aemeasurable measurable_from_top.aemeasurable ha hb h
  simpa only [lintegral_count] using h1

theorem sum_split (S : Finset ι) (f g : ι → ℝ≥0∞) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a + b = 1) :
    ∑ i ∈ S, f i ^ a * g i ^ b ≤ (∑ i ∈ S, f i) ^ a * (∑ i ∈ S, g i) ^ b := by
  have h1 := tsum_split (fun i : ↥S => f i) (fun i : ↥S => g i) ha hb h
  simpa only [tsum_fintype, Finset.sum_coe_sort S f, Finset.sum_coe_sort S g,
    Finset.sum_coe_sort S fun i => f i ^ a * g i ^ b] using h1

/-- Two fractional powers with exponents of sum one, for a sum of expectations. -/
theorem sum_lintegral_split (S : Finset ι) {f g : ι → Ω → ℝ≥0∞}
    (hf : ∀ i ∈ S, AEMeasurable (f i) μ) (hg : ∀ i ∈ S, AEMeasurable (g i) μ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 1) :
    ∑ i ∈ S, ∫⁻ ω, f i ω ^ a * g i ω ^ b ∂μ ≤
      (∑ i ∈ S, ∫⁻ ω, f i ω ∂μ) ^ a * (∑ i ∈ S, ∫⁻ ω, g i ω ∂μ) ^ b :=
  (Finset.sum_le_sum fun i hi => ENNReal.lintegral_mul_norm_pow_le (hf i hi) (hg i hi) ha hb h).trans
    (sum_split S _ _ ha hb h)

/-- A common volume factor leaves a product of fractional powers. -/
theorem split_volume {N A K : ℝ≥0∞} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 1) :
    (N * A) ^ a * (N * K) ^ b = N * (A ^ a * K ^ b) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ ha, ENNReal.mul_rpow_of_nonneg _ _ hb]
  calc _ = N ^ a * N ^ b * (A ^ a * K ^ b) := by ring
    _ = _ := by rw [← ENNReal.rpow_add_of_nonneg _ _ ha hb, h, ENNReal.rpow_one]

/-- A random weight costs a small power of the mean. -/
theorem sum_lintegral_weight (S : Finset ι) {f V : ι → Ω → ℝ≥0∞}
    (hf : ∀ i ∈ S, AEMeasurable (f i) μ) (hV : ∀ i ∈ S, AEMeasurable (V i) μ) {θ : ℝ}
    (h0 : 0 < θ) (h1 : θ < 1) {N A K : ℝ≥0∞} (hA : ∑ i ∈ S, ∫⁻ ω, f i ω ∂μ ≤ N * A)
    (hK : ∑ i ∈ S, ∫⁻ ω, V i ω ^ (1 / (1 - θ)) * f i ω ∂μ ≤ N * K) :
    ∑ i ∈ S, ∫⁻ ω, V i ω * f i ω ∂μ ≤ N * (A ^ θ * K ^ (1 - θ)) := by
  have h2 : 0 < 1 - θ := sub_pos.mpr h1
  have he (v x : ℝ≥0∞) : v * x = x ^ θ * (v ^ (1 / (1 - θ)) * x) ^ (1 - θ) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ h2.le, ← ENNReal.rpow_mul, one_div_mul_cancel h2.ne',
      ENNReal.rpow_one, mul_left_comm, ← ENNReal.rpow_add_of_nonneg _ _ h0.le h2.le,
      add_sub_cancel, ENNReal.rpow_one]
  rw [Finset.sum_congr rfl fun i _ => lintegral_congr fun ω => he (V i ω) (f i ω)]
  refine (sum_lintegral_split S hf (fun i hi => ((hV i hi).pow_const _).mul (hf i hi)) h0.le h2.le
    (add_sub_cancel θ 1)).trans ?_
  rw [← split_volume h0.le h2.le (add_sub_cancel θ 1)]
  exact mul_le_mul' (ENNReal.rpow_le_rpow hA h0.le) (ENNReal.rpow_le_rpow hK h2.le)

/-- A power of a sum against a sum of powers with positive weights. -/
theorem tsum_rpow_le (G w : ι → ℝ≥0∞) {k : ℝ} (hk : 1 ≤ k) (h0 : ∀ i, w i ≠ 0)
    (ht : ∀ i, w i ≠ ⊤) :
    (∑' i, G i) ^ k ≤ (∑' i, w i) ^ (k - 1) * ∑' i, G i ^ k * w i ^ (1 - k) := by
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  have ha : 0 ≤ 1 / k := by positivity
  have hb : 0 ≤ 1 - 1 / k := sub_nonneg.mpr ((div_le_one hk0).mpr hk)
  have he (i : ι) : G i = (G i ^ k * w i ^ (1 - k)) ^ (1 / k) * w i ^ (1 - 1 / k) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ ha, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      mul_one_div_cancel hk0.ne', ENNReal.rpow_one, mul_assoc, ← ENNReal.rpow_add _ _ (h0 i) (ht i)]
    have : (1 - k) * (1 / k) + (1 - 1 / k) = 0 := by field_simp; ring
    rw [this, ENNReal.rpow_zero, mul_one]
  have h := tsum_split (fun i => G i ^ k * w i ^ (1 - k)) w ha hb (add_sub_cancel _ _)
  simp only [← he] at h
  refine (ENNReal.rpow_le_rpow h hk0.le).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ hk0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hk0.ne', ENNReal.rpow_one, mul_comm, sub_mul, one_mul,
    one_div_mul_cancel hk0.ne']

/-- The norm of a countable sum is at most the sum of the norms. -/
theorem lintegral_tsum_rpow [Countable ι] {G : ι → Ω → ℝ≥0∞} (hG : ∀ i, AEMeasurable (G i) μ)
    {k : ℝ} (hk : 1 ≤ k) {w : ι → ℝ≥0∞} (h0 : ∀ i, w i ≠ 0) (ht : ∀ i, w i ≠ ⊤) {K : ℝ≥0∞}
    (h : ∀ i, ∫⁻ ω, G i ω ^ k ∂μ ≤ K * w i ^ k) :
    ∫⁻ ω, (∑' i, G i ω) ^ k ∂μ ≤ K * (∑' i, w i) ^ k := by
  have hm (i : ι) : AEMeasurable (fun ω => G i ω ^ k * w i ^ (1 - k)) μ :=
    ((hG i).pow_const _).mul_const _
  calc ∫⁻ ω, (∑' i, G i ω) ^ k ∂μ
      ≤ ∫⁻ ω, (∑' i, w i) ^ (k - 1) * ∑' i, G i ω ^ k * w i ^ (1 - k) ∂μ :=
        lintegral_mono fun ω => tsum_rpow_le _ _ hk h0 ht
    _ = (∑' i, w i) ^ (k - 1) * ∑' i, ∫⁻ ω, G i ω ^ k * w i ^ (1 - k) ∂μ := by
        rw [lintegral_const_mul'' _ (AEMeasurable.tsum hm), lintegral_tsum hm]
    _ ≤ (∑' i, w i) ^ (k - 1) * ∑' i, K * w i := by
        refine mul_le_mul_right (tsum_le_tsum fun i => ?_) _
        rw [lintegral_mul_const'' _ ((hG i).pow_const _)]
        refine (mul_le_mul_left (h i) _).trans (le_of_eq ?_)
        rw [mul_assoc, ← ENNReal.rpow_add _ _ (h0 i) (ht i), add_sub_cancel, ENNReal.rpow_one]
    _ = _ := by
        rw [ENNReal.tsum_mul_left, mul_left_comm]
        congr 1
        nth_rw 2 [← ENNReal.rpow_one (∑' i, w i)]
        rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hk) zero_le_one, sub_add_cancel]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell
end

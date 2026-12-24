module

public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Moment
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-! The Cauchy inequality with a random weight which is at least one: one factor is
divided by the weight and the other one is multiplied by it.  -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact

open MeasureTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m₁ m₂ m₃ : ℕ → ℝ}

theorem sum_integral_weight_le (s : Finset ι) {f g W : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Moderate μ m₁ (f i)) (hg : ∀ i ∈ s, Moderate μ m₂ (g i))
    (hW : ∀ i ∈ s, Moderate μ m₃ (W i)) (h1 : ∀ i ∈ s, ∀ᵐ ω ∂μ, 1 ≤ W i ω) {A B : ℝ}
    (hA : ∑ i ∈ s, ∫ ω, f i ω ^ 2 / W i ω ∂μ ≤ A)
    (hB : ∑ i ∈ s, ∫ ω, W i ω * g i ω ^ 2 ∂μ ≤ B) :
    ∑ i ∈ s, ∫ ω, |f i ω * g i ω| ∂μ ≤ √A * √B := by
  have hs (i : ι) (hi : i ∈ s) : AEStronglyMeasurable (fun ω => √(W i ω)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable (hW i hi).measurable
  have ef (i : ι) (hi : i ∈ s) : ∀ᵐ ω ∂μ, (f i ω / √(W i ω)) ^ 2 = f i ω ^ 2 / W i ω := by
    filter_upwards [h1 i hi] with ω h
    rw [div_pow, Real.sq_sqrt (by linarith)]
  have eg (i : ι) (hi : i ∈ s) : ∀ᵐ ω ∂μ, (√(W i ω) * g i ω) ^ 2 = W i ω * g i ω ^ 2 := by
    filter_upwards [h1 i hi] with ω h
    rw [mul_pow, Real.sq_sqrt (by linarith)]
  have mf (i : ι) (hi : i ∈ s) : MemLp (fun ω => f i ω / √(W i ω)) 2 μ := by
    refine (hf i hi).memLp_two.mono ?_ ?_
    · simp only [div_eq_mul_inv]
      exact (hf i hi).measurable.mul (hs i hi).aemeasurable.inv.aestronglyMeasurable
    · filter_upwards [h1 i hi] with ω h
      rw [norm_div, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact div_le_self (norm_nonneg _) (Real.one_le_sqrt.mpr h)
  have mg (i : ι) (hi : i ∈ s) : MemLp (fun ω => √(W i ω) * g i ω) 2 μ := by
    have hm : AEStronglyMeasurable (fun ω => √(W i ω) * g i ω) μ :=
      (hs i hi).mul (hg i hi).measurable
    refine (memLp_two_iff_integrable_sq hm).mpr ?_
    refine ((hW i hi).mul ((hg i hi).mul (hg i hi))).integrable_one.congr ?_
    filter_upwards [eg i hi] with ω h
    rw [h]
    ring
  have h := sum_integral_mul_le s mf mg
    ((Finset.sum_congr rfl fun i hi => integral_congr_ae (ef i hi)).trans_le hA)
    ((Finset.sum_congr rfl fun i hi => integral_congr_ae (eg i hi)).trans_le hB)
  refine (Finset.sum_congr rfl fun i hi => integral_congr_ae ?_).trans_le h
  filter_upwards [h1 i hi] with ω h
  have : √(W i ω) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  change |_| = |_|
  congr 1
  field_simp

/-- Interpolation of the mean square between the first and the third moment. -/
theorem sum_integral_sq_le (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Moderate μ m₁ (f i))
    {A B : ℝ} (hA : ∑ i ∈ s, ∫ ω, |f i ω| ∂μ ≤ A) (hB : ∑ i ∈ s, ∫ ω, |f i ω| ^ 3 ∂μ ≤ B) :
    ∑ i ∈ s, ∫ ω, f i ω ^ 2 ∂μ ≤ √A * √B := by
  have hs (i : ι) (hi : i ∈ s) : AEStronglyMeasurable (fun ω => √|f i ω|) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable (hf i hi).measurable.norm
  have e1 (i : ι) (ω : Ω) : √|f i ω| ^ 2 = |f i ω| := Real.sq_sqrt (abs_nonneg _)
  have e2 (i : ι) (ω : Ω) : (|f i ω| * √|f i ω|) ^ 2 = |f i ω| ^ 3 := by
    rw [mul_pow, e1]
    ring
  have hm (i : ι) (hi : i ∈ s) : AEStronglyMeasurable (fun ω => |f i ω| * √|f i ω|) μ :=
    (hf i hi).measurable.norm.mul (hs i hi)
  have h := sum_integral_mul_le s (f := fun i ω => √|f i ω|) (g := fun i ω => |f i ω| * √|f i ω|)
    (fun i hi => (memLp_two_iff_integrable_sq (hs i hi)).mpr
      (by simpa only [e1, pow_one] using (hf i hi).integrable 1))
    (fun i hi => (memLp_two_iff_integrable_sq (hm i hi)).mpr
      (by simpa only [e2] using (hf i hi).integrable 3))
    (by simpa only [e1] using hA) (by simpa only [e2] using hB)
  refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => integral_congr_ae (.of_forall fun ω => ?_)) h
  change f i ω ^ 2 = |√|f i ω| * (|f i ω| * √|f i ω|)|
  rw [abs_of_nonneg (by positivity), show √|f i ω| * (|f i ω| * √|f i ω|) =
    |f i ω| * √|f i ω| ^ 2 by ring, e1, ← sq, sq_abs]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact
end

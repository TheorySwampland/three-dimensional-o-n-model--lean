module

public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Moment
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The Bessel inequality for a finite family of nearly orthogonal functions. The
pairings with one function are bounded by its norm, by the norms of the family
and by the largest row sum of the bounds for the mutual products. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple

open MeasureTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {s : Finset ι} {Φ : Ω → ℝ}
  {f : ι → Ω → ℝ} {w : ι → ι → ℝ} {m : ι → ℝ} {Λ : ℝ}

theorem sum_weight_le (hw : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ w i j) (hs : ∀ i j, w i j = w j i)
    (hr : ∀ i ∈ s, ∑ j ∈ s, w i j ≤ Λ) :
    ∑ i ∈ s, ∑ j ∈ s, w i j * (m i * m j) ≤ Λ * ∑ i ∈ s, m i ^ 2 := by
  have h1 : ∑ i ∈ s, ∑ j ∈ s, w i j * (m i * m j) ≤
      ∑ i ∈ s, ∑ j ∈ s, (w i j * m i ^ 2 / 2 + w j i * m j ^ 2 / 2) := by
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
    rw [hs j i]
    have h := mul_nonneg (hw i hi j hj) (sq_nonneg (m i - m j))
    linarith only [h]
  have h2 : ∑ i ∈ s, ∑ j ∈ s, w j i * m j ^ 2 / 2 = ∑ i ∈ s, ∑ j ∈ s, w i j * m i ^ 2 / 2 :=
    Finset.sum_comm
  refine h1.trans ?_
  simp only [Finset.sum_add_distrib]
  rw [h2, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← Finset.sum_add_distrib]
  have h3 : ∑ j ∈ s, (w i j * m i ^ 2 / 2 + w i j * m i ^ 2 / 2) = (∑ j ∈ s, w i j) * m i ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => add_halves _
  rw [h3]
  exact mul_le_mul_of_nonneg_right (hr i hi) (sq_nonneg _)

theorem bessel_le (hΦ : MemLp Φ 2 μ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ)
    (hw : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ w i j) (hs : ∀ i j, w i j = w j i)
    (hr : ∀ i ∈ s, ∑ j ∈ s, w i j ≤ Λ)
    (h : ∀ i ∈ s, ∀ j ∈ s, |∫ ω, f i ω * f j ω ∂μ| ≤ w i j * (m i * m j)) :
    (∑ i ∈ s, ∫ ω, Φ ω * f i ω ∂μ) ^ 2 ≤ (∫ ω, Φ ω ^ 2 ∂μ) * (Λ * ∑ i ∈ s, m i ^ 2) := by
  let F (ω : Ω) := ∑ i ∈ s, f i ω
  have hF : MemLp F 2 μ := memLp_finsetSum s hf
  have h1 : ∑ i ∈ s, ∫ ω, Φ ω * f i ω ∂μ = ∫ ω, Φ ω * F ω ∂μ := by
    have hp (i) (hi : i ∈ s) : Integrable (fun ω => Φ ω * f i ω) μ := hΦ.integrable_mul (hf i hi)
    rw [← integral_finsetSum s hp]
    simp only [F, Finset.mul_sum]
  have h2 : ∫ ω, F ω ^ 2 ∂μ = ∑ i ∈ s, ∑ j ∈ s, ∫ ω, f i ω * f j ω ∂μ := by
    have hi (i) (hi : i ∈ s) (j) (hj : j ∈ s) : Integrable (fun ω => f i ω * f j ω) μ :=
      (hf i hi).integrable_mul (hf j hj)
    have e : (fun ω => F ω ^ 2) = fun ω => ∑ i ∈ s, ∑ j ∈ s, f i ω * f j ω := by
      funext ω
      rw [sq, Finset.sum_mul_sum]
    rw [e, integral_finsetSum s fun i hi' => integrable_finsetSum s fun j hj => hi i hi' j hj]
    exact Finset.sum_congr rfl fun i hi' => integral_finsetSum s fun j hj => hi i hi' j hj
  have h3 : ∫ ω, F ω ^ 2 ∂μ ≤ Λ * ∑ i ∈ s, m i ^ 2 := by
    rw [h2]
    exact (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
      (le_abs_self _).trans (h i hi j hj)).trans (sum_weight_le hw hs hr)
  have hP : 0 ≤ ∫ ω, Φ ω ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hQ : 0 ≤ ∫ ω, F ω ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rw [h1, ← sq_abs]
  calc |∫ ω, Φ ω * F ω ∂μ| ^ 2 ≤ (√(∫ ω, Φ ω ^ 2 ∂μ) * √(∫ ω, F ω ^ 2 ∂μ)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_integral_le_integral_abs.trans
          (Compact.integral_mul_le hΦ hF)) 2
    _ = (∫ ω, Φ ω ^ 2 ∂μ) * ∫ ω, F ω ^ 2 ∂μ := by rw [mul_pow, Real.sq_sqrt hP, Real.sq_sqrt hQ]
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 hP

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple
end

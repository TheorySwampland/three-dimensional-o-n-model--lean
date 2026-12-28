module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Interpolate.Scalar
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A weighted finite sum of random variables. The largest
normalized summand controls the whole sum, and its moment is at
most the sum of all the normalized moments. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Interpolate

open MeasureTheory Finset

variable {ι : Type*} {s : Finset ι} {w : ι → ℝ} {B D y : ℝ} {p : ℕ}

theorem weighted (hs : s.Nonempty) (hw : ∀ i ∈ s, 0 < w i)
    (hd : 0 ≤ D) (h : ∑ i ∈ s, w i ≤ D) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hy : 0 ≤ y) (hu : y ≤ ∑ i ∈ s, f i) :
    y^p ≤ D^p * ∑ i ∈ s, (f i/w i)^p := by
  obtain ⟨j,hj,hj'⟩ := exists_max_image s (fun i => f i/w i) hs
  have hz := div_nonneg (hf j hj) (hw j hj).le
  have he : y ≤ D * (f j/w j) := by
    refine hu.trans (le_trans ?_ (mul_le_mul_of_nonneg_right h hz))
    rw [sum_mul]
    exact sum_le_sum fun i hi => (div_le_iff₀' (hw i hi)).mp (hj' i hi)
  refine (pow_le_pow_left₀ hy he p).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (single_le_sum
    (f := fun i => (f i/w i)^p)
    (fun i hi => pow_nonneg (div_nonneg (hf i hi) (hw i hi).le) _) hj) (pow_nonneg hd p)

variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [CompactSpace Ω]
    [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} {Z : ι → Ω → ℝ}

theorem gather (hp : 0 < p) (hb : 0 ≤ B) (hd : 1 ≤ D) (hs : s.Nonempty)
    (hw : ∀ i ∈ s, 0 < w i) (hw' : ∀ i ∈ s, w i ≤ 1) (h : ∑ i ∈ s, w i ≤ D)
    (hc : ∀ i ∈ s, Continuous (Z i)) (hz : ∀ i ∈ s, ∀ x, 0 ≤ Z i x)
    (hy : ∀ x, 0 ≤ Y x) (hu : ∀ x, Y x ≤ ∑ i ∈ s, Z i x)
    (hh : ∀ i ∈ s, (∫ x, Z i x ^ p ∂μ) ≤ 2 * B^p * (w i)^(2*p)) :
    (∫ x, Y x ^ p ∂μ) ≤ (2*D*D*B)^p := by
  have hd₀ := zero_le_one.trans hd
  have hi (i : ι) (h' : i ∈ s) : Integrable (fun x => (Z i x/w i)^p) μ :=
    int ((hc i h').div_const (w i)) p
  have he (i : ι) (h' : i ∈ s) :
      (∫ x, (Z i x/w i)^p ∂μ) ≤ 2 * B^p * w i := by
    simp_rw [div_pow]
    rw [integral_div]
    refine (div_le_div_of_nonneg_right (hh i h') (pow_nonneg (hw i h').le p)).trans ?_
    rw [mul_comm (2:ℕ),pow_mul,sq (w i^p),← mul_assoc,
      mul_div_cancel_right₀ _ (pow_pos (hw i h') p).ne']
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [pow_one] using pow_le_pow_of_le_one (hw i h').le (hw' i h') hp
  have h₀ (x : Ω) : Y x^p ≤ D^p * ∑ i ∈ s, (Z i x/w i)^p :=
    weighted hs hw hd₀ h (fun i h' => hz i h' x) (hy x) (hu x)
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => pow_nonneg (hy x) p)
    ((integrable_finsetSum s hi).const_mul (D^p)) (ae_of_all _ h₀)).trans ?_
  rw [integral_const_mul,integral_finsetSum _ hi]
  have h₂ := sum_le_sum he
  rw [← mul_sum] at h₂
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left h (by positivity))
  refine (mul_le_mul_of_nonneg_left h₃ (pow_nonneg hd₀ p)).trans ?_
  have h₄ : 2 * D ≤ (2 * D)^p := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ 2*D) hp
  calc
    D^p * (2 * B^p * D) = (2*D) * (D^p*B^p) := by ring
    _ ≤ (2*D)^p * (D^p*B^p) := mul_le_mul_of_nonneg_right h₄ (by positivity)
    _ = _ := by rw [← mul_pow,← mul_pow,← mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Interpolate

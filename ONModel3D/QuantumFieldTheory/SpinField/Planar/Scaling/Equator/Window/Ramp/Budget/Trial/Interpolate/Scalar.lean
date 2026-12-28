module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Split a nonnegative variable at a deterministic threshold.
The two pieces use only the first and the doubled moments. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Interpolate

open MeasureTheory

variable {p : ℕ} {z T B : ℝ}

theorem high (hz : 0 ≤ z) (ht : 0 < T) (h : T ≤ z) :
    z^p ≤ z^(2*p) / T^p := by
  rw [le_div_iff₀ (by positivity),mul_comm (2:ℕ),pow_mul,sq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le h _) (by positivity)

theorem pieces (hp : 0 < p) (hz : 0 ≤ z) (ht : 0 < T) :
    z^p ≤ z * (T^p / T) + z^(2*p) / T^p := by
  rcases le_total T z with h | h
  · exact (high hz ht h).trans (le_add_of_nonneg_left (by positivity))
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [pow_succ' z,pow_succ T,mul_div_cancel_right₀ _ ht.ne']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz h _) hz

variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [CompactSpace Ω]
    [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ}

theorem int (hf : Continuous f) (p : ℕ) : Integrable (fun x => f x ^ p) μ :=
  (hf.pow p).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem zero_moment (hp : 0 < p) (hf : Continuous f) (hz : ∀ x, 0 ≤ f x)
    (hh : (∫ x, f x ^ (2*p) ∂μ) ≤ 0) : (∫ x, f x ^ p ∂μ) = 0 := by
  have hn (x : Ω) := pow_nonneg (hz x) (2*p)
  have he := (integral_eq_zero_iff_of_nonneg hn (int hf (2*p))).mp
    (le_antisymm hh (integral_nonneg hn))
  apply (integral_eq_zero_iff_of_nonneg (fun x => pow_nonneg (hz x) p) (int hf p)).mpr
  filter_upwards [he] with x hx
  change f x ^ (2*p) = 0 at hx
  change f x ^ p = 0
  rw [eq_zero_of_pow_eq_zero hx,zero_pow hp.ne']

theorem terminal (hp : 0 < p) (hf : Continuous f) (hz : ∀ x, 0 ≤ f x)
    (hb : 0 ≤ B) (hh : (∫ x, f x ^ (2*p) ∂μ) ≤ B^(2*p)) :
    (∫ x, f x ^ p ∂μ) ≤ 2 * B^p := by
  rcases hb.eq_or_lt with h | h
  · rw [← h,zero_pow (by positivity)] at hh
    rw [zero_moment hp hf hz hh]
    positivity
  have hi := (int (μ := μ) hf (2*p)).div_const (B^p)
  have he (x : Ω) : f x ^ p ≤ B^p + f x^(2*p)/B^p := by
    rcases le_total (f x) B with hl | hl
    · exact (pow_le_pow_left₀ (hz x) hl p).trans (le_add_of_nonneg_right
        (div_nonneg (pow_nonneg (hz x) _) (by positivity)))
    exact (high (hz x) h hl).trans (le_add_of_nonneg_left (by positivity))
  refine (integral_mono (int hf p) ((integrable_const _).add hi) he).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) hi,integral_div,integral_const,probReal_univ,one_smul,
    two_mul (B^p)]
  refine add_le_add le_rfl ((div_le_div_of_nonneg_right hh (pow_nonneg h.le p)).trans ?_)
  rw [mul_comm (2:ℕ),pow_mul,sq,mul_div_cancel_right₀ _ (by positivity)]

theorem split_moment (hp : 0 < p) (hf : Continuous f) (hz : ∀ x, 0 ≤ f x)
    (ht : 0 < T) :
    (∫ x, f x ^ p ∂μ) ≤
      (∫ x, f x ∂μ) * (T^p / T) + (∫ x, f x^(2*p) ∂μ) / T^p := by
  have h₁ := (hf.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)).mul_const (T^p / T)
  have h₂ := (int (μ := μ) hf (2*p)).div_const (T^p)
  refine (integral_mono (int hf p) (h₁.add h₂) (fun x => pieces hp (hz x) ht)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add h₁ h₂,integral_mul_const,integral_div]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Interpolate

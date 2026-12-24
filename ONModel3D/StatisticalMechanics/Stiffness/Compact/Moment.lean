module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Random variables with bounds on all moments, their sums and products, and the
Cauchy inequality for a sum over sites of expectations.  -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact

open MeasureTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m m' : ℕ → ℝ} {f g : Ω → ℝ}

/-- The absolute moments of f are bounded by the sequence m. -/
structure Moderate (μ : Measure Ω) (m : ℕ → ℝ) (f : Ω → ℝ) : Prop where
  measurable : AEStronglyMeasurable f μ
  integrable : ∀ q : ℕ, Integrable (fun ω => |f ω| ^ q) μ
  le : ∀ q : ℕ, ∫ ω, |f ω| ^ q ∂μ ≤ m q

namespace Moderate

theorem nonneg (h : Moderate μ m f) (q : ℕ) : 0 ≤ m q :=
  (integral_nonneg fun _ => pow_nonneg (abs_nonneg _) q).trans (h.le q)

theorem mono (h : Moderate μ m f) (hm : ∀ q, m q ≤ m' q) : Moderate μ m' f :=
  ⟨h.measurable, h.integrable, fun q => (h.le q).trans (hm q)⟩

theorem integrable_one (h : Moderate μ m f) : Integrable f μ := by
  refine (integrable_norm_iff h.measurable).mp ?_
  simpa using h.integrable 1

theorem memLp_two (h : Moderate μ m f) : MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq h.measurable).mpr (by simpa using h.integrable 2)

theorem integral_sq (h : Moderate μ m f) : ∫ ω, f ω ^ 2 ∂μ ≤ m 2 := by simpa using h.le 2

theorem of_le (h : Moderate μ m f) (hg : AEStronglyMeasurable g μ)
    (hl : ∀ᵐ ω ∂μ, |g ω| ≤ |f ω|) : Moderate μ m g := by
  have hi (q : ℕ) : Integrable (fun ω => |g ω| ^ q) μ := by
    refine (h.integrable q).mono' (hg.norm.pow q) ?_
    filter_upwards [hl] with ω hω
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) q)]
    exact pow_le_pow_left₀ (abs_nonneg _) hω q
  refine ⟨hg, hi, fun q => (integral_mono_ae (hi q) (h.integrable q) ?_).trans (h.le q)⟩
  filter_upwards [hl] with ω hω
  exact pow_le_pow_left₀ (abs_nonneg _) hω q

protected theorem abs (h : Moderate μ m f) : Moderate μ m fun ω => |f ω| :=
  h.of_le h.measurable.norm (.of_forall fun ω => by rw [abs_abs])

protected theorem neg (h : Moderate μ m f) : Moderate μ m fun ω => -f ω :=
  h.of_le h.measurable.neg (.of_forall fun ω => by rw [abs_neg])

private theorem product_le (a b : ℝ) (q : ℕ) :
    |a * b| ^ q ≤ |a| ^ (2 * q) + |b| ^ (2 * q) := by
  rw [abs_mul, mul_pow, mul_comm 2 q, pow_mul, pow_mul]
  nlinarith [sq_nonneg (|a| ^ q - |b| ^ q), sq_nonneg (|a| ^ q), sq_nonneg (|b| ^ q)]

private theorem sum_le (a b : ℝ) (q : ℕ) : |a + b| ^ q ≤ 2 ^ q * (|a| ^ q + |b| ^ q) := by
  have ha := pow_nonneg (abs_nonneg a) q
  have hb := pow_nonneg (abs_nonneg b) q
  have h : |a + b| ≤ 2 * max |a| |b| := by
    have := abs_add_le a b
    linarith [le_max_left |a| |b|, le_max_right |a| |b|]
  refine (pow_le_pow_left₀ (abs_nonneg _) h q).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases max_cases |a| |b| with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

protected theorem mul (hf : Moderate μ m f) (hg : Moderate μ m' g) :
    Moderate μ (fun q => m (2 * q) + m' (2 * q)) fun ω => f ω * g ω := by
  have hm : AEStronglyMeasurable (fun ω => f ω * g ω) μ := hf.measurable.mul hg.measurable
  have hs (q : ℕ) := (hf.integrable (2 * q)).add (hg.integrable (2 * q))
  have hi (q : ℕ) : Integrable (fun ω => |f ω * g ω| ^ q) μ := by
    refine (hs q).mono' (hm.norm.pow q) (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) q)]
    exact product_le _ _ q
  refine ⟨hm, hi, fun q => (integral_mono (hi q) (hs q) fun ω => product_le _ _ q).trans ?_⟩
  exact (integral_add (hf.integrable _) (hg.integrable _)).trans_le
    (add_le_add (hf.le _) (hg.le _))

protected theorem add (hf : Moderate μ m f) (hg : Moderate μ m' g) :
    Moderate μ (fun q => 2 ^ q * (m q + m' q)) fun ω => f ω + g ω := by
  have hm : AEStronglyMeasurable (fun ω => f ω + g ω) μ := hf.measurable.add hg.measurable
  have hs (q : ℕ) := ((hf.integrable q).add (hg.integrable q)).const_mul (2 ^ q)
  have hi (q : ℕ) : Integrable (fun ω => |f ω + g ω| ^ q) μ := by
    refine (hs q).mono' (hm.norm.pow q) (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) q)]
    exact sum_le _ _ q
  refine ⟨hm, hi, fun q => (integral_mono (hi q) (hs q) fun ω => sum_le _ _ q).trans ?_⟩
  refine (integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (integral_add (hf.integrable _) (hg.integrable _)).trans_le
    (add_le_add (hf.le _) (hg.le _))

protected theorem sub (hf : Moderate μ m f) (hg : Moderate μ m' g) :
    Moderate μ (fun q => 2 ^ q * (m q + m' q)) fun ω => f ω - g ω := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem of_bound [IsProbabilityMeasure μ] {c : ℝ} (hf : AEStronglyMeasurable f μ)
    (h : ∀ᵐ ω ∂μ, |f ω| ≤ c) : Moderate μ (fun q => c ^ q) f := by
  have hb (q : ℕ) : ∀ᵐ ω ∂μ, |f ω| ^ q ≤ c ^ q := by
    filter_upwards [h] with ω hω
    exact pow_le_pow_left₀ (abs_nonneg _) hω q
  have hi (q : ℕ) : Integrable (fun ω => |f ω| ^ q) μ := by
    refine Integrable.of_bound (hf.norm.pow q) (c ^ q) ?_
    filter_upwards [hb q] with ω hω
    rwa [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) q)]
  exact ⟨hf, hi, fun q => (integral_mono_ae (hi q) (integrable_const _) (hb q)).trans_eq
    (by simp)⟩

end Moderate

/-- The Cauchy inequality for one expectation. -/
theorem integral_mul_le (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ ω, |f ω * g ω| ∂μ ≤ √(∫ ω, f ω ^ 2 ∂μ) * √(∫ ω, g ω ^ 2 ∂μ) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (.of_forall fun ω => abs_nonneg (f ω)) (.of_forall fun ω => abs_nonneg (g ω))
    (by simpa using hf.norm) (by simpa using hg.norm)
  simp only [abs_mul]
  simpa [Real.sqrt_eq_rpow] using h

theorem sqrt_mul_sqrt_le {A B X : ℝ} (hA : 0 ≤ A) (hX : 0 ≤ X) (h : A * B ≤ X ^ 2) :
    √A * √B ≤ X := by
  rw [← Real.sqrt_mul hA]
  exact (Real.sqrt_le_left hX).mpr h

/-- The Cauchy inequality for the product of a sum over sites and an expectation. -/
theorem sum_integral_mul_le (s : Finset ι) {f g : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ)
    (hg : ∀ i ∈ s, MemLp (g i) 2 μ) {A B : ℝ} (hA : ∑ i ∈ s, ∫ ω, f i ω ^ 2 ∂μ ≤ A)
    (hB : ∑ i ∈ s, ∫ ω, g i ω ^ 2 ∂μ ≤ B) :
    ∑ i ∈ s, ∫ ω, |f i ω * g i ω| ∂μ ≤ √A * √B := by
  have h0 (f : ι → Ω → ℝ) (i : ι) : 0 ≤ ∫ ω, f i ω ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  refine (Finset.sum_le_sum fun i hi => integral_mul_le (hf i hi) (hg i hi)).trans ?_
  refine (Real.sum_sqrt_mul_sqrt_le s (h0 f) (h0 g)).trans ?_
  exact mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact
end

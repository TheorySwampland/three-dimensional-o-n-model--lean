module

public import ONModel3D.StatisticalMechanics.Prism.Sampling.Spectral
public import ONModel3D.StatisticalMechanics.Prism.Sampling.Smoothing

/-! From strip bounds to odd moments. The supports and radii are in the
angular-frequency convention of ising-ii/prism/sampling.md, lines 18–70.
Only the samples used by the current truncation need a uniform bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling

open Filter MeasureTheory
open scoped Topology

open Complex
open scoped ContDiff

variable {r : ℕ → ℕ} {B : ℕ → ℝ} {C ε : ℝ}
  {f : ℕ → ℂ → ℂ} {a b : ℕ → ℂ} {h : ℝ → ℂ}

structure Samples (r : ℕ → ℕ) (B : ℕ → ℝ) (C : ℝ)
    (f : ℕ → ℂ → ℂ) (a : ℕ → ℂ) : Prop where
  wide : Tendsto r atTop atTop
  rate : Tendsto (fun n => B n - 2 * Real.log (r n : ℝ)) atTop atBot
  nonneg : 0 ≤ C
  strip : ∀ᶠ n in atTop, 0 ≤ B n ∧
    (∀ z : ℂ, |z.re| ≤ (r n:ℝ) → DifferentiableAt ℂ (f n) z) ∧
    (∀ z : ℂ, |z.re| ≤ (r n:ℝ) → ‖f n z‖ ≤ C * Real.exp (B n * |z.re|))
  bounded : ∀ᶠ n in atTop, ∀ k < r n / 2, ‖f n (halfIndex k)‖ ≤ C
  limit : ∀ k, Tendsto (fun n => f n (halfIndex k)) atTop (𝓝 (a k))

def coefficients (a : ℕ → ℂ) (h : ℝ → ℂ) (k : ℕ) : ℂ :=
  a k * laplace h (halfIndex k)

namespace Samples

variable (p : Samples r B C f a)
include p

theorem subseq {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Samples (r ∘ φ) (B ∘ φ) C (f ∘ φ) a :=
  ⟨p.wide.comp hφ,p.rate.comp hφ,p.nonneg,hφ.eventually p.strip,hφ.eventually p.bounded,
    fun k => (p.limit k).comp hφ⟩

theorem axis : ∀ᶠ n in atTop, Continuous (fun y : ℝ => f n (y * I)) ∧
    ∀ y : ℝ, ‖f n (y*I)‖ ≤ C := by
  filter_upwards [p.strip] with n hn
  have h0 (y : ℝ) : |((y:ℂ)*I).re| ≤ (r n:ℝ) := by simp
  constructor
  · refine continuous_iff_continuousAt.mpr fun y => ?_
    have hI : Continuous (fun t : ℝ => (t:ℂ) * I) := Complex.continuous_ofReal.mul continuous_const
    exact (hn.2.1 _ (h0 y)).continuousAt.tendsto.comp (hI.tendsto y)
  · intro y
    simpa using hn.2.2 _ (h0 y)

theorem smoothed_strip (hc : ContDiff ℝ ∞ h) (hs : HasCompactSupport h)
    (he : 0 < ε) (hsub : tsupport h ⊆ Set.Icc (-ε) ε) :
    ∀ᶠ n in atTop,
      (∀ z : ℂ, |z.re| ≤ (r n:ℝ) → DifferentiableAt ℂ (fun z => f n z * laplace h z) z) ∧
      ∀ z : ℂ, |z.re| ≤ (r n:ℝ) →
        ‖f n z * laplace h z‖ ≤
          (C * decayConstant h * Real.exp ((B n + ε) * r n)) / (1 + z.im^2) := by
  filter_upwards [p.strip] with n hn
  refine ⟨fun z hz => (hn.2.1 z hz).mul (differentiable_laplace_compact hc.continuous hs z),
    fun z hz => ?_⟩
  have hd : ∀ t ∈ Set.Icc (-ε) ε, z.re * t ≤ ε * |z.re| := by
    intro t ht
    refine (le_abs_self _).trans ?_
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ht) (abs_nonneg _)
  rw [norm_mul]
  refine (mul_le_mul (hn.2.2 z hz) (norm_laplace_le hc hs hsub z _ hd)
    (norm_nonneg _) (mul_nonneg p.nonneg (Real.exp_pos _).le)).trans ?_
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_mul_mul_comm,← Real.exp_add,← add_mul]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz (add_nonneg hn.1 he.le)))
    (mul_nonneg p.nonneg (decayConstant_nonneg _))

theorem smoothed_samples (hc : ContDiff ℝ ∞ h) (hs : HasCompactSupport h)
    (he : 0 < ε) (hsub : tsupport h ⊆ Set.Icc (-ε) ε) :
    ∀ᶠ n in atTop, ∀ k < r n / 2,
      laplace (smooth (f n) h) (halfIndex k) = coefficients (fun i => f n (halfIndex i)) h k := by
  filter_upwards [p.smoothed_strip hc hs he hsub,p.wide.eventually (eventually_gt_atTop 0)]
    with n hn hr k hk
  exact laplace_inverseLine (Nat.cast_pos.mpr hr) hn.1 hn.2
    (by rw [abs_of_pos (halfIndex_pos _)]; exact halfIndex_lt hk)

end Samples

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling
end

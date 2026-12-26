module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Tensor.Reading

/-! At the last latent direction of a column a complex phase is needed.
Its new edge consumes at most twice the column's scalar contribution,
both in each entry and in root mean square over the two readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Tensor

open Finset Function Large.Wick
open Stiffness.Predict (dot read lifted lift avg rms state Bessel Fits coordinate)
open scoped ComplexConjugate

variable {τ κ Ω : Type*} [Fintype κ]

open Stiffness.Predict (avg_const_mul sqrt_avg_add_le avg_mono)

theorem lift_change (ζ : τ → κ → ℝ) (D : τ → τ → κ → κ → ℂ)
    (v : τ → κ → ℝ) (e : ℂ) (a b : τ) :
    lift (lifted ζ) (fun a b k l => D a b k l + (1 - e ^ 2) * ((v a k:ℂ) * v b l)) a b =
      lift (lifted ζ) D a b + (1 - e ^ 2) * ((read ζ v a * read ζ v b : ℝ) : ℂ) := by
  simp only [lift, mul_add, sum_add_distrib, Stiffness.Predict.read, Complex.ofReal_mul,
    Complex.ofReal_sum, sum_mul_sum]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun l _ => by simp only [lifted]; ring

variable [Fintype Ω]

def Independent (ζ : Ω → τ → κ → ℝ) : Prop :=
  ∀ {a b : τ}, a ≠ b → ∀ (y : Column τ κ) {f : κ → ℝ}, ∑ k, f k ^ 2 ≤ 1 →
    avg (fun σ => read (ζ σ) (y.image f) a ^ 2 * read (ζ σ) (y.image f) b ^ 2) ≤
      y.radius a ^ 2 * y.radius b ^ 2

variable {ζ : Ω → τ → κ → ℝ} {q r : τ → τ → ℝ} {K : ℝ}
  {D : τ → τ → κ → κ → ℂ} {y : Column τ κ} {f : κ → ℝ}

theorem square_mean (hζ : Independent ζ) (hf : ∑ k, f k ^ 2 ≤ 1)
    {a b : τ} (hab : a ≠ b) :
    √(avg fun σ => (2 * |read (ζ σ) (y.image f) a * read (ζ σ) (y.image f) b|) ^ 2) ≤
      2 * (y.radius a * y.radius b) := by
  have hy := mul_nonneg (y.nonneg a) (y.nonneg b)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  simp only [mul_pow, sq_abs, avg_const_mul]
  exact mul_le_mul_of_nonneg_left (hζ hab y hf) (by norm_num)

theorem spend (h : Fits ζ q K D (fun a b => r a b + y.radius a * y.radius b))
    (hζ : Independent ζ) (hf : ∑ k, f k ^ 2 ≤ 1) {e : ℂ} (he : ‖e‖ = 1) :
    Fits ζ q K (fun a b k l => D a b k l +
      (1 - e ^ 2) * ((y.image f a k:ℂ) * y.image f b l)) r := by
  have he₂ : ‖1 - e ^ 2‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one, norm_pow, he]; norm_num)
  refine ⟨fun a b k l => by rw [h.symm]; ring, fun a b hab => ?_, fun a b k l => ?_⟩
  · have hm := square_mean (y := y) hζ hf hab
    have ht := sqrt_avg_add_le (fun σ => ‖lift (lifted (ζ σ)) D a b‖)
      (fun σ => 2 * |read (ζ σ) (y.image f) a * read (ζ σ) (y.image f) b|)
    have h₀ := ht.trans (add_le_add le_rfl hm)
    rw [← le_sub_iff_add_le]
    refine le_trans ?_ (h₀.trans ?_)
    · refine Real.sqrt_le_sqrt (avg_mono fun σ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
      rw [lift_change]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right he₂ (abs_nonneg _)
    · have hr := h.mean a b hab
      unfold rms at hr
      linarith
  · have hv : ‖(1 - e ^ 2) * ((y.image f a k:ℂ) * y.image f b l)‖ ≤
        2 * (y.radius a * y.radius b) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
      exact mul_le_mul he₂ (mul_le_mul (y.entry_le hf a k) (y.entry_le hf b l)
        (abs_nonneg _) (y.nonneg a)) (by positivity) zero_le_two
    have ht := (norm_add_le (D a b k l) _).trans (add_le_add le_rfl hv)
    linarith only [ht, h.entry a b k l]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Tensor
end

module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Trace.Insertion
public import ONModel3D.StatisticalMechanics.LeeYang.ExpIntegral

/-! The endpoint insertion bound also holds after tilting by an
exponential of a product of two unit multipliers, with the scalar exponential
as the extra factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trace

open MeasureTheory PhaseDiagram LeeYang
open Large.Spectrum (Mirror)
open scoped ComplexConjugate

variable {N : ℕ+} {T : Type} [Fintype T] {x y : T} {W : (T → Spin N) → ℂ} {B : ℝ}

theorem Inserts.norm_le (h : Inserts x y W B) : ‖∫ σ, W σ ∂prior T N‖ ≤ B := by
  simpa only [one_mul] using h (f := fun _ => 1) (g := fun _ => 1)
    continuous_const continuous_const (fun _ => norm_one.le) (fun _ => norm_one.le)

theorem Inserts.tilt (h : Inserts x y W B) (hW : Continuous W) {r : ℝ} (hr : 0 ≤ r)
    {a b : Spin N → ℂ} (ha : Continuous a) (hb : Continuous b)
    (hA : ∀ s, ‖a s‖ ≤ 1) (hB : ∀ s, ‖b s‖ ≤ 1) :
    Inserts x y (fun σ => Complex.exp ((r : ℂ) * (a (σ x) * b (σ y))) * W σ)
      (Real.exp r * B) := by
  intro f g hf hg hF hG
  let U (σ : T → Spin N) := a (σ x) * b (σ y)
  let L (σ : T → Spin N) := f (σ x) * g (σ y) * W σ
  have hU : Continuous U := (ha.comp (continuous_apply x)).mul (hb.comp (continuous_apply y))
  have hL : Continuous L := ((hf.comp (continuous_apply x)).mul (hg.comp (continuous_apply y))).mul hW
  have hs := LeeYang.hasSum_exp_integral (prior T N) hL hU r
  have hr' : HasSum (fun n : ℕ => (r^n / n.factorial) * B) (Real.exp r * B) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp r).mul_right B
  have he (σ : T → Spin N) : f (σ x) * g (σ y) *
      (Complex.exp ((r : ℂ) * (a (σ x) * b (σ y))) * W σ) =
      Complex.exp ((r : ℂ) * U σ) * L σ := by unfold U L; ring
  simp only [he]
  refine hs.norm_le_of_bounded hr' fun n => ?_
  have hn : 0 ≤ r ^ n / n.factorial := div_nonneg (pow_nonneg hr _) (Nat.cast_nonneg _)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
  refine mul_le_mul_of_nonneg_left ?_ hn
  have he' (σ : T → Spin N) : U σ ^ n * L σ =
      (a (σ x) ^ n * f (σ x)) * (b (σ y) ^ n * g (σ y)) * W σ := by
    unfold U L
    rw [mul_pow]
    ring
  simp only [he']
  apply h (f := fun s => a s ^ n * f s) (g := fun s => b s ^ n * g s)
    ((ha.pow n).mul hf) ((hb.pow n).mul hg)
  · intro s
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hA s))).trans (hF s)
  · intro s
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hB s))).trans (hG s)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trace
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Noise.Smooth
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Characteristic tests of the signed report law

An exponential moment with twice the requested frequency controls
the absolute integral of the n-th series term by a geometric bound.
It is uniform in the mesh after the frequency has been fixed.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal BoundedContinuousFunction

variable {m : ℕ} {noise : ProbabilityMeasure ℝ} {w : (Fin m → ℝ) → ℝ}

open Metric
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X : Observable}
    {S : SpinConfiguration 2 → (Fin m → ℝ)} {B : ℝ}

variable {F G : Observable} {q : ProbabilityMeasure (SpinConfiguration 2)}

theorem term_bound (x : ℝ) (n : ℕ) :
    |x| ^ n / (n.factorial : ℝ) ≤ (1 / 2 : ℝ) ^ n * Real.exp (2 * |x|) := by
  have hx : 0 ≤ 2 * |x| := by positivity
  have he := (Finset.single_le_sum (f := fun j : ℕ =>
    (2 * |x|) ^ j / (j.factorial : ℝ)) (fun _ _ => by positivity)
    (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans (Real.sum_le_exp_of_nonneg hx _)
  rw [mul_pow, mul_div_assoc] at he
  rwa [one_div, inv_pow, le_inv_mul_iff₀ (by positivity : (0 : ℝ) < 2^n)]

private theorem geometric (B : ℝ) : Summable (fun n : ℕ => (1/2 : ℝ) ^ n * B) :=
  (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).mul_right _

private theorem scalar_series (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hF : Continuous F) :
    HasSum (fun n : ℕ => (∫ σ, F σ ^ n ∂ν.toMeasure) / (n.factorial : ℝ))
      (∫ σ, Real.exp (F σ) ∂ν.toMeasure) := by
  let f (n : ℕ) := fun σ => F σ ^ n / (n.factorial : ℝ)
  have hi (n) : Integrable (f n) ν.toMeasure :=
    (IsBoundedObservable.of_continuous ((hF.pow n).div_const _)).integrable _
  let g := fun σ => Real.exp (2 * |F σ|)
  have hg : Integrable g ν.toMeasure :=
    (IsBoundedObservable.of_continuous (continuous_const.mul hF.abs).rexp).integrable _
  have hs : Summable (fun n => ∫ σ, ‖f n σ‖ ∂ν.toMeasure) := by
    refine .of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun n => ?_) (geometric (∫ σ, g σ ∂ν.toMeasure))
    rw [← integral_const_mul]
    refine integral_mono (hi n).norm (hg.const_mul _) fun σ => ?_
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
    exact term_bound _ _
  have he := hasSum_integral_of_summable_integral_norm hi hs
  have hsum (σ) : (∑' n, f n σ) = Real.exp (F σ) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (F σ)).tsum_eq
  simp_rw [hsum] at he
  simpa only [f, integral_div] using he

theorem pressure_of_moments (hF : Continuous F) (hG : Continuous G)
    (h : ∀ n : ℕ, (∫ σ, F σ ^ n ∂q.toMeasure) ≤ ∫ σ, G σ ^ n ∂ν.toMeasure) :
    (∫ σ, Real.exp (F σ) ∂q.toMeasure) ≤ ∫ σ, Real.exp (G σ) ∂ν.toMeasure :=
  hasSum_le (fun n => div_le_div_of_nonneg_right (h n) (Nat.cast_nonneg _))
    (scalar_series q hF) (scalar_series ν hG)

def factor (n : ℕ) : ℂ := Complex.I ^ n / (n.factorial : ℂ)

theorem factor_norm (n : ℕ) : ‖factor n‖ = 1 / (n.factorial : ℝ) := by
  simp [factor]

theorem integrable_pressure (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hX : IsBoundedObservable X) (hF : Continuous F) :
    Integrable (fun σ => |X σ| * Real.exp (2 * |F σ|)) ν.toMeasure := by
  have hf : IsBoundedObservable (fun σ => Real.exp (2 * |F σ|)) :=
    .of_continuous (continuous_const.mul hF.abs).rexp
  have hx : IsBoundedObservable (fun σ => |X σ|) := by
    obtain ⟨h, A, ha⟩ := hX
    exact ⟨continuous_abs.measurable.comp h, A, fun σ => (abs_abs _).le.trans (ha σ)⟩
  exact (hx.mul hf).integrable ν

def summand (X F : Observable) (n : ℕ) (σ : SpinConfiguration 2) : ℂ :=
  ((X σ * F σ ^ n : ℝ) : ℂ) * factor n

theorem summand_integrable (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hX : IsBoundedObservable X) (hF : Continuous F) (n : ℕ) :
    Integrable (summand X F n) ν.toMeasure :=
  ((hX.mul (.of_continuous (hF.pow n))).integrable ν).ofReal.mul_const _

theorem summand_bound (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hX : IsBoundedObservable X) (hF : Continuous F) (n : ℕ) :
    (∫ σ, ‖summand X F n σ‖ ∂ν.toMeasure) ≤ (1 / 2 : ℝ) ^ n *
      ∫ σ, |X σ| * Real.exp (2 * |F σ|) ∂ν.toMeasure := by
  rw [← integral_const_mul]
  refine integral_mono (summand_integrable ν hX hF n).norm
    ((integrable_pressure ν hX hF).const_mul _) fun σ => ?_
  rw [summand, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, factor_norm,
    mul_assoc, mul_one_div, mul_left_comm _ |X σ|]
  exact mul_le_mul_of_nonneg_left (term_bound _ _) (abs_nonneg _)

theorem expansion (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hX : IsBoundedObservable X) (hF : Continuous F) :
    HasSum (fun n => ∫ σ, summand X F n σ ∂ν.toMeasure)
      (∫ σ, X σ • Complex.exp ((F σ : ℂ) * Complex.I) ∂ν.toMeasure) := by
  have he (σ) : (∑' n, summand X F n σ) = X σ • Complex.exp ((F σ : ℂ) * Complex.I) := by
    rw [Complex.exp_eq_exp_ℂ, Complex.real_smul]
    refine HasSum.tsum_eq ?_
    refine ((NormedSpace.expSeries_div_hasSum_exp ((F σ : ℂ) * Complex.I)).mul_left
      (X σ : ℂ)).congr_fun ?_
    intro n
    simp only [summand, factor, Complex.ofReal_mul, Complex.ofReal_pow, mul_pow, div_eq_mul_inv,
      mul_assoc]
  simp_rw [← he]
  exact hasSum_integral_of_summable_integral_norm (summand_integrable ν hX hF)
    (.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (summand_bound ν hX hF) (geometric _))

/-- The fixed-frequency limit rests only on the real powers and one
uniform exponential estimate for the absolute weight. -/
theorem exponential_limit {P Y : ℕ → Observable}
    (hP : ∀ k, IsBoundedObservable (P k)) (hY : ∀ k, Continuous (Y k))
    (hb : ∀ᶠ k in atTop, (∫ σ, |P k σ| * Real.exp (2 * |Y k σ|) ∂ν.toMeasure) ≤ B)
    (hp : ∀ r : ℕ, Tendsto (fun k => ∫ σ, P k σ * Y k σ ^ r ∂ν.toMeasure) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ σ, P k σ • Complex.exp ((Y k σ : ℂ) * Complex.I) ∂ν.toMeasure)
      atTop (𝓝 0) := by
  let f := fun k n => ∫ σ, summand (P k) (Y k) n σ ∂ν.toMeasure
  have hs (n : ℕ) : Tendsto (fun k => f k n) atTop (𝓝 (0 : ℂ)) := by
    have he := ((Complex.continuous_ofReal.tendsto _).comp (hp n)).mul_const (factor n)
    rw [Complex.ofReal_zero, zero_mul] at he
    refine he.congr fun k => ?_
    simp only [f, summand, integral_mul_const, integral_complex_ofReal, Function.comp_apply]
  have he : ∀ᶠ k in atTop, ∀ r, ‖f k r‖ ≤ (1/2 : ℝ)^r * B := by
    filter_upwards [hb] with k hk r
    exact (norm_integral_le_integral_norm _).trans
      ((summand_bound ν (hP k) (hY k) r).trans
        (mul_le_mul_of_nonneg_left hk (by positivity)))
  have ht := tendsto_tsum_of_dominated_convergence (g := fun _ => 0) (geometric B) hs he
  rw [tsum_zero] at ht
  exact ht.congr fun k => (expansion ν (hP k) (hY k)).tsum_eq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report
end

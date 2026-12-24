module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Soup
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! The integral of the exponential of a positive combination of characters. If every
product of the characters has a nonnegative integral, the exponential series
is a gas of letters -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator


open scoped ENNReal
open MeasureTheory

variable {X L A : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν] [Fintype L]
  [AddCommMonoid A] {μ : L → A} {w : L → ℝ} {χ : L → X → ℂ} {ψ : A → X → ℂ} {C : ℝ} {H : A → ℝ}

/-- The exponent. -/
def exponent (w : L → ℝ) (χ : L → X → ℂ) (x : X) : ℂ := ∑ l, (w l : ℂ) * χ l x

omit [MeasurableSpace X] in
theorem norm_exponent_le (hw : ∀ l, 0 ≤ w l) (h1 : ∀ l x, ‖χ l x‖ ≤ 1) (x : X) :
    ‖exponent w χ x‖ ≤ ∑ l, w l := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw l)]
  exact mul_le_of_le_one_right (hw l) (h1 l x)

omit [AddCommMonoid A] in
theorem integrable_character (hw : ∀ l, 0 ≤ w l) (hm : ∀ l, Measurable (χ l))
    (hψ : ∀ m, Measurable (ψ m)) (h1 : ∀ l x, ‖χ l x‖ ≤ 1) (h2 : ∀ m x, ‖ψ m x‖ ≤ C) (n : ℕ)
    (m : A) : Integrable (fun x => ψ m x * exponent w χ x ^ n) ν := by
  have hS : Measurable (exponent w χ) :=
    Finset.measurable_sum _ fun l _ => measurable_const.mul (hm l)
  refine Integrable.of_bound ((hψ m).mul (hS.pow_const n)).aestronglyMeasurable
    (C * (∑ l, w l) ^ n) (.of_forall fun x => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_mul (h2 m x) (pow_le_pow_left₀ (norm_nonneg _) (norm_exponent_le hw h1 x) n)
    (pow_nonneg (norm_nonneg _) n) ((norm_nonneg _).trans (h2 m x))

theorem step_character (hw : ∀ l, 0 ≤ w l) (hm : ∀ l, Measurable (χ l))
    (hψ : ∀ m, Measurable (ψ m)) (h1 : ∀ l x, ‖χ l x‖ ≤ 1) (h2 : ∀ m x, ‖ψ m x‖ ≤ C)
    (hs : ∀ m l x, ψ (m + μ l) x = ψ m x * χ l x) (h0 : ∀ m, 0 ≤ H m)
    (hH : ∀ m, ∫ x, ψ m x ∂ν = H m) (n : ℕ) : ∀ m, ∃ p : ℝ, 0 ≤ p ∧
      ∫ x, ψ m x * exponent w χ x ^ n ∂ν = p ∧
        (step μ fun l => ENNReal.ofReal (w l))^[n] (fun m => ENNReal.ofReal (H m)) m =
          ENNReal.ofReal p := by
  induction n with
  | zero => exact fun m => ⟨H m,h0 m,by simpa using hH m,rfl⟩
  | succ n ih =>
    choose p hp h3 h4 using ih
    refine fun m => ⟨∑ l, w l * p (m + μ l),Finset.sum_nonneg fun l _ => mul_nonneg (hw l) (hp _),
      ?_,?_⟩
    · have he (x : X) : ψ m x * exponent w χ x ^ (n + 1) =
          ∑ l, (w l : ℂ) * (ψ (m + μ l) x * exponent w χ x ^ n) := by
        simp only [hs]
        rw [pow_succ', exponent, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      simp only [he]
      rw [integral_finsetSum _ fun l _ =>
        (integrable_character hw hm hψ h1 h2 n (m + μ l)).const_mul _]
      push_cast
      exact Finset.sum_congr rfl fun l _ => by rw [integral_const_mul, h3]
    · rw [Function.iterate_succ_apply', step, tsum_fintype,
        ENNReal.ofReal_sum_of_nonneg fun l _ => mul_nonneg (hw l) (hp _)]
      exact Finset.sum_congr rfl fun l _ => by rw [h4, ENNReal.ofReal_mul (hw l)]

/-- The exponential series of a positive combination of characters. -/
theorem soup_character (hw : ∀ l, 0 ≤ w l) (hm : ∀ l, Measurable (χ l))
    (hψ : ∀ m, Measurable (ψ m)) (h1 : ∀ l x, ‖χ l x‖ ≤ 1) (h2 : ∀ m x, ‖ψ m x‖ ≤ C)
    (hs : ∀ m l x, ψ (m + μ l) x = ψ m x * χ l x) (h0 : ∀ m, 0 ≤ H m)
    (hH : ∀ m, ∫ x, ψ m x ∂ν = H m) (m : A) :
    soup μ (fun l => ENNReal.ofReal (w l)) (fun m => ENNReal.ofReal (H m)) m =
      ENNReal.ofReal (∫ x, ψ m x * Complex.exp (exponent w χ x) ∂ν).re := by
  choose p hp h3 h4 using fun n => step_character (ν := ν) hw hm hψ h1 h2 hs h0 hH n m
  let F (n : ℕ) (x : X) : ℂ := (n.factorial : ℂ)⁻¹ * (ψ m x * exponent w χ x ^ n)
  have hF (n : ℕ) : Integrable (F n) ν := (integrable_character hw hm hψ h1 h2 n m).const_mul _
  have hf (n : ℕ) : (0:ℝ) ≤ (n.factorial : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hn (n : ℕ) (x : X) : ‖F n x‖ ≤ C * ((∑ l, w l) ^ n / n.factorial) := by
    rw [norm_mul, norm_inv, Complex.norm_natCast, norm_mul, norm_pow, div_eq_mul_inv,
      mul_left_comm, mul_comm (_ ^ n : ℝ), ← mul_assoc]
    calc
      _ = (n.factorial : ℝ)⁻¹ * (‖ψ m x‖ * ‖exponent w χ x‖ ^ n) := by ring
      _ ≤ (n.factorial : ℝ)⁻¹ * (C * (∑ l, w l) ^ n) := mul_le_mul_of_nonneg_left
        (mul_le_mul (h2 m x) (pow_le_pow_left₀ (norm_nonneg _) (norm_exponent_le hw h1 x) n)
          (pow_nonneg (norm_nonneg _) n) ((norm_nonneg _).trans (h2 m x))) (hf n)
      _ = _ := by ring
  have hS : Summable fun n => ∫ x, ‖F n x‖ ∂ν := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _) (fun n =>
      (integral_mono (hF n).norm (integrable_const _) (hn n)).trans_eq ?_)
        (((Real.summable_pow_div_factorial (∑ l, w l)).mul_left C).mul_left (ν.real Set.univ))
    rw [integral_const, smul_eq_mul]
  have hi := hasSum_integral_of_summable_integral_norm hF hS
  have he (x : X) : ∑' n, F n x = ψ m x * Complex.exp (exponent w χ x) := by
    have h := (NormedSpace.expSeries_div_hasSum_exp (exponent w χ x)).mul_left (ψ m x)
    rw [Complex.exp_eq_exp_ℂ, ← h.tsum_eq]
    exact tsum_congr fun n => by simp only [F]; ring
  have hv (n : ℕ) : ∫ x, F n x ∂ν = (((n.factorial : ℝ)⁻¹ * p n : ℝ) : ℂ) := by
    rw [integral_const_mul, h3]
    push_cast
    rfl
  simp only [he, hv] at hi
  have hr := (Complex.hasSum_re hi)
  simp only [Complex.ofReal_re] at hr
  rw [← hr.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (hf n) (hp n)) hr.summable]
  refine tsum_congr fun n => ?_
  rw [h4, ENNReal.ofReal_mul (hf n), ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr n.factorial_pos),
    ENNReal.ofReal_natCast]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator
end

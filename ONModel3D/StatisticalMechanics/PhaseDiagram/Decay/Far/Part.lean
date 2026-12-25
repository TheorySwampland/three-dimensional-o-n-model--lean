module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Charge
public import Mathlib.Analysis.Convex.Integral

/-! The part of charge one of a continuous observable of a box. It is local, does not
increase the mean square, and reads every window like the observable itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far

open MeasureTheory Set
open Duration (Window window)
open Ratio (IsLocal against continuous_window)
open scoped ComplexConjugate Real

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}
  {U : SpinConfiguration N → ℂ}

/-- The uniform law of the angle. -/
def angle : Measure ℝ := ENNReal.ofReal (2 * π)⁻¹ • volume.restrict (Ioc 0 (2 * π))

instance : IsProbabilityMeasure angle := ⟨by
  have hp : (0:ℝ) < 2 * π := by positivity
  rw [angle, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hp.ne', ENNReal.ofReal_one]⟩

theorem integral_angle (f : ℝ → ℂ) :
    ∫ s, f s ∂angle = ((2 * π)⁻¹ : ℝ) • ∫ s in (0:ℝ)..(2 * π), f s := by
  rw [angle, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    intervalIntegral.integral_of_le (by positivity)]

/-- The part of charge one. -/
def part (h : i ≠ j) (U : SpinConfiguration N → ℂ) (σ : SpinConfiguration N) : ℂ :=
  ∫ s, Complex.exp (s * Complex.I) * U (turn h s σ) ∂angle

theorem continuous_kernel (h : i ≠ j) (hU : Continuous U) :
    Continuous fun p : SpinConfiguration N × ℝ =>
      Complex.exp (p.2 * Complex.I) * U (turn h p.2 p.1) :=
  (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul
    continuous_const)).mul (hU.comp (continuous_turn h))

theorem exists_bound (hU : Continuous U) : ∃ B : ℝ, ∀ σ, ‖U σ‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_univ (X := SpinConfiguration N)).exists_bound_of_continuousOn
    hU.continuousOn
  exact ⟨B, fun σ => hB σ (mem_univ σ)⟩

theorem continuous_part (h : i ≠ j) (hU : Continuous U) : Continuous (part h U) := by
  have he : part h U = fun σ => ((2 * π)⁻¹ : ℝ) •
      ∫ s in (0:ℝ)..(2 * π), Complex.exp (s * Complex.I) * U (turn h s σ) :=
    funext fun σ => integral_angle _
  have hc := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := fun (σ : SpinConfiguration N) (s : ℝ) => Complex.exp (s * Complex.I) * U (turn h s σ))
    (continuous_kernel h hU) 0 (2 * π)
  rw [he]
  exact Continuous.const_smul hc ((2 * π)⁻¹ : ℝ)

theorem part_local (h : i ≠ j) (hU : Continuous U) {r : ℕ}
    (hl : ∀ σ τ, EqOn σ τ (box r : Set Site) → U σ = U τ) : IsLocal i j (part h U) r where
  continuous := continuous_part h hU
  locality σ τ he := by
    refine integral_congr_ae (.of_forall fun s => ?_)
    dsimp only
    rw [hl (turn h s σ) (turn h s τ) fun x hx => ?_]
    refine Subtype.ext (PiLp.ext fun k => ?_)
    rw [turn_apply, turn_apply, he hx]
  charge h' t σ := by
    change part h U (turn h t σ) = _
    rw [part, part, integral_angle, integral_angle, mul_smul_comm]
    congr 1
    set g : ℝ → ℂ := fun s => Complex.exp (s * Complex.I) * U (turn h s σ) with hg
    have hper : Function.Periodic g (2 * π) := fun s => by
      simp only [hg, turn_period]
      congr 1
      rw [Complex.ofReal_add, add_mul, Complex.exp_add]
      have : Complex.exp (((2 * π : ℝ) : ℂ) * Complex.I) = 1 := by
        push_cast; exact Complex.exp_two_pi_mul_I
      rw [this, mul_one]
    have h1 : ∀ s : ℝ, Complex.exp (s * Complex.I) * U (turn h s (turn h t σ)) =
        Complex.exp (↑(-t) * Complex.I) * g (s + t) := fun s => by
      simp only [hg, turn_add]
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast; ring
    simp only [h1]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right g t]
    congr 1
    have h2 := hper.intervalIntegral_add_eq t 0
    rw [zero_add] at h2
    rw [zero_add, add_comm (2 * π) t, h2]

theorem integrable_pair {f : SpinConfiguration N × ℝ → ℂ} (hf : Continuous f) {B : ℝ}
    (hB : ∀ p, ‖f p‖ ≤ B) : Integrable f (ν.toMeasure.prod angle) :=
  Integrable.of_bound hf.aestronglyMeasurable B (.of_forall hB)

theorem norm_kernel (h : i ≠ j) (U : SpinConfiguration N → ℂ) (s : ℝ) (σ : SpinConfiguration N) :
    ‖Complex.exp (s * Complex.I) * U (turn h s σ)‖ = ‖U (turn h s σ)‖ := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The mean square does not increase. -/
theorem square_part (hi : Threshold.BoundaryState β ν) (h : i ≠ j) (hU : Continuous U) :
    square ν (part h U) ≤ square ν U := by
  obtain ⟨B, hB⟩ := exists_bound hU
  have hturn := continuous_turn (N := N) h
  have hs : Continuous fun p : SpinConfiguration N × ℝ => ‖U (turn h p.2 p.1)‖ ^ 2 :=
    ((hU.comp hturn).norm).pow 2
  have hi2 : Integrable (fun p : SpinConfiguration N × ℝ => ‖U (turn h p.2 p.1)‖ ^ 2)
      (ν.toMeasure.prod angle) :=
    Integrable.of_bound hs.aestronglyMeasurable (B ^ 2) (.of_forall fun p => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hB _) 2)
  have hpt (σ : SpinConfiguration N) : ‖part h U σ‖ ^ 2 ≤ ∫ s, ‖U (turn h s σ)‖ ^ 2 ∂angle := by
    have hc : Continuous fun s : ℝ => ‖U (turn h s σ)‖ :=
      (hU.comp (hturn.comp (continuous_const.prodMk continuous_id))).norm
    have h1 : ‖part h U σ‖ ≤ ∫ s, ‖U (turn h s σ)‖ ∂angle :=
      (norm_integral_le_integral_norm _).trans_eq
        (integral_congr_ae (.of_forall fun s => norm_kernel h U s σ))
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    exact (even_two.convexOn_pow (𝕜 := ℝ)).map_integral_le (continuous_pow 2).continuousOn isClosed_univ
      (.of_forall fun _ => mem_univ _)
      (Integrable.of_bound hc.aestronglyMeasurable B (.of_forall fun s => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hB _))
      (Integrable.of_bound (hc.pow 2).aestronglyMeasurable (B ^ 2) (.of_forall fun s => by
        rw [Function.comp_apply, Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hB _) 2))
  calc _ ≤ ∫ σ, ∫ s, ‖U (turn h s σ)‖ ^ 2 ∂angle ∂ν.toMeasure := by
        refine integral_mono_of_nonneg (.of_forall fun σ => sq_nonneg _) hi2.integral_prod_left
          (.of_forall hpt)
    _ = ∫ s, ∫ σ, ‖U (turn h s σ)‖ ^ 2 ∂ν.toMeasure ∂angle := integral_integral_swap hi2
    _ = ∫ _s, square ν U ∂angle := integral_congr_ae (.of_forall fun s =>
        Growth.integral_preserving (turn_preserving hi h s) (F := fun σ => ‖U σ‖ ^ 2) (hU.norm.pow 2))
    _ = _ := by simp

/-- The part of charge one reads every window like the observable itself. -/
theorem against_part (hi : Threshold.BoundaryState β ν) (h : i ≠ j) (hU : Continuous U)
    (w : Window) : against i j ν (part h U) w = against i j ν U w := by
  obtain ⟨B, hB⟩ := exists_bound hU
  have hw := continuous_window i j w
  obtain ⟨K, hK⟩ := exists_bound hw
  have hc : Continuous fun p : SpinConfiguration N × ℝ =>
      Complex.exp (p.2 * Complex.I) * U (turn h p.2 p.1) * conj (window i j w p.1) :=
    (continuous_kernel h hU).mul (Complex.continuous_conj.comp (hw.comp continuous_fst))
  have hint : Integrable (fun p : SpinConfiguration N × ℝ =>
      Complex.exp (p.2 * Complex.I) * U (turn h p.2 p.1) * conj (window i j w p.1))
      (ν.toMeasure.prod angle) :=
    integrable_pair hc (B := B * K) fun p => by
      rw [norm_mul, norm_kernel, RCLike.norm_conj]
      exact mul_le_mul (hB _) (hK _) (norm_nonneg _) ((norm_nonneg _).trans (hB p.1))
  have hcU : Continuous fun σ => U σ * conj (window i j w σ) :=
    hU.mul (Complex.continuous_conj.comp hw)
  have hcP : Continuous fun σ => part h U σ * conj (window i j w σ) :=
    (continuous_part h hU).mul (Complex.continuous_conj.comp hw)
  rw [against, against, ← Ratio.re_integral hcU, ← Ratio.re_integral hcP]
  congr 1
  calc _ = ∫ σ, ∫ s, Complex.exp (s * Complex.I) * U (turn h s σ) * conj (window i j w σ) ∂angle
        ∂ν.toMeasure := integral_congr_ae (.of_forall fun σ => (integral_mul_const _ _).symm)
    _ = ∫ s, ∫ σ, Complex.exp (s * Complex.I) * U (turn h s σ) * conj (window i j w σ)
        ∂ν.toMeasure ∂angle := integral_integral_swap hint
    _ = ∫ _s, (∫ σ, U σ * conj (window i j w σ) ∂ν.toMeasure) ∂angle := by
        refine integral_congr_ae (.of_forall fun s => ?_)
        dsimp only
        rw [← Growth.integral_preserving (turn_preserving hi h s) hcU]
        refine integral_congr_ae (.of_forall fun σ => ?_)
        have h1 : window i j w (turn h s σ) = Complex.exp (↑(-s) * Complex.I) * window i j w σ :=
          Ratio.window_rotate h s w σ
        have h2 : conj (Complex.exp (↑(-s) * Complex.I)) = Complex.exp (s * Complex.I) := by
          rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
          congr 1
          push_cast; ring
        simp only [h1, map_mul, h2]
        ring
    _ = _ := by simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far
end

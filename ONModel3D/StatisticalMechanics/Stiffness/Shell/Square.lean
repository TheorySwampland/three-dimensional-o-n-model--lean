module

public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Loose
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! The mean square of the potential of a nonnegative source at the representatives
in the retained set, with the weights of the sites, on a box of radius l. It is
of the order of the power 26/25 of R / l,
continuity/scalar-variance/shell.md (11) and continuity/variable.md (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell

open MeasureTheory
open Color
open Mark (Axes)
open Stiffness.Geometry (cube bondsIn box_eq_cube)
open Stiffness.Compact (Source bulk Moments Energy Moderate)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped ENNReal NNReal

section Large

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d f : Ω → ℝ}

theorem mul_le_powers (x y : ℝ≥0∞) : x * y ≤ x ^ (35/34 : ℝ) + y ^ (35:ℝ) := by
  rcases le_total y (x ^ (1/34 : ℝ)) with h | h
  · refine (mul_le_mul_right h x).trans (le_trans (le_of_eq ?_) le_self_add)
    nth_rw 1 [← ENNReal.rpow_one x]
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  · have h1 := ENNReal.rpow_le_rpow h (by norm_num : (0:ℝ) ≤ 34)
    rw [← ENNReal.rpow_mul] at h1
    norm_num only [ENNReal.rpow_one] at h1
    refine (mul_le_mul_left h1 y).trans (le_trans (le_of_eq ?_) le_add_self)
    nth_rw 2 [← ENNReal.rpow_one y]
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num

/-- The part of the weighted square with a weight above the threshold. -/
theorem lintegral_large (hd : Measurable d) {C : ℝ≥0∞}
    (hC : ∫⁻ ω, ENNReal.ofReal (d ω) ^ (7/4 : ℝ) ∂μ ≤ C) {m : ℕ → ℝ} (hf : Moderate μ m f) {τ : ℝ}
    (hτ : 0 < τ) : ∫⁻ ω, {ω | τ < d ω}.indicator
      (fun ω => ENNReal.ofReal (d ω) * ‖f ω‖ₑ ^ (2:ℝ)) ω ∂μ ≤
        (C + ENNReal.ofReal (1 + m ⌈(70:ℝ)⌉₊)) * ENNReal.ofReal (τ ^ (-(7/10) : ℝ)) := by
  have h1 (ω : Ω) : {ω | τ < d ω}.indicator (fun ω => ENNReal.ofReal (d ω) * ‖f ω‖ₑ ^ (2:ℝ)) ω ≤
      (ENNReal.ofReal (d ω) ^ (7/4 : ℝ) + ‖f ω‖ₑ ^ (70:ℝ)) * ENNReal.ofReal (τ ^ (-(7/10) : ℝ)) := by
    by_cases hω : τ < d ω
    swap
    · rw [Set.indicator_of_notMem hω]
      exact zero_le
    rw [Set.indicator_of_mem hω]
    have h0 : 0 < d ω := hτ.trans hω
    have h2 : ENNReal.ofReal (d ω) ≤
        ENNReal.ofReal (d ω) ^ (17/10 : ℝ) * ENNReal.ofReal (τ ^ (-(7/10) : ℝ)) := by
      rw [ENNReal.ofReal_rpow_of_nonneg h0.le (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 := Real.rpow_le_rpow_of_nonpos hτ hω.le (by norm_num : (-(7/10) : ℝ) ≤ 0)
      calc d ω = d ω ^ (17/10 : ℝ) * d ω ^ (-(7/10) : ℝ) := by
            rw [← Real.rpow_add h0]
            norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
    have h3 := mul_le_powers (ENNReal.ofReal (d ω) ^ (17/10 : ℝ)) (‖f ω‖ₑ ^ (2:ℝ))
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h3
    have e1 : (17/10 * (35/34) : ℝ) = 7/4 := by norm_num
    have e2 : (2 * 35 : ℝ) = 70 := by norm_num
    rw [e1, e2] at h3
    refine (mul_le_mul_left h2 _).trans ((le_of_eq ?_).trans (mul_le_mul_left h3 _))
    ring
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left (hd.ennreal_ofReal.pow_const _)]
  exact mul_le_mul_left (add_le_add hC (lintegral_rpow_le hf (by norm_num))) _

end Large

variable {N : ℕ+} {β t : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : ℕ}

/-- The fourth moment of the average at the representatives. -/
theorem exists_settled_mean (hβ : 0 ≤ β) (hm : Moments β E ν) (hr : Retain.HasRetainedSet β E ν t)
    (L₀ : ℕ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ R : ℕ, 1 ≤ R → ∀ Q g, Source L₀ R Q g → (∀ x, 0 ≤ g x) → ∀ l : ℕ, R ≤ l →
        ∫⁻ σ, (∑ x ∈ box l, ‖settled β E t R Q g x σ‖ₑ) ^ (4:ℝ) ∂ν.toMeasure ≤
          (((2 * l + 1 : ℕ) : ℝ≥0∞) ^ 3) ^ (4:ℝ) * (C * ((R:ℝ≥0∞) / l) ^ (18/5 : ℝ)) := by
  obtain ⟨m, hm'⟩ := exists_moderate hm L₀
  obtain ⟨C₀, hC₀, h1⟩ := exists_total hβ hm L₀
  obtain ⟨b, B, hb⟩ := exists_nearby hr
  obtain ⟨C, hC, h2⟩ := exists_mean hb m hC₀
  have ht := hr.positive
  let T : ℝ≥0∞ := ENNReal.ofReal t⁻¹
  refine ⟨T ^ (4:ℝ) * C, ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    ENNReal.ofReal_ne_top) hC, fun R hR Q g hg h0 l hl => ?_⟩
  let Y (x : Site) (σ : SpinConfiguration N) : ℝ :=
    height β 0 (amplitude E.p σ) x * bulk β E R Q g x σ
  have h3 := h2 Y (fun x => lifted_moderate hβ (hm' R hR Q g hg x)) l
    (((2 * l + 1 : ℕ) : ℝ≥0∞) ^ 3) ((R:ℝ≥0∞) / l) (hR.trans hl) (scale_le_one hR hl)
    (inv_le_scale hR) (box l) (box (2 * l))
    (by rw [box_eq_cube, Geometry.cube_card]; exact le_of_eq (Nat.cast_pow _ 3))
    (fun x hx z hz => ?_) ((h1 R hR Q g hg h0 l hl).trans (mul_le_mul_left
      (ENNReal.rpow_le_rpow (pow_le_pow_left' (by exact_mod_cast (by omega : l ≤ 2 * l + 1)) 3)
        (by norm_num)) _))
  swap
  · refine (Pressure.box_mem_iff _ _).mpr fun i => ?_
    have h4 := (Pressure.box_mem_iff _ _).mp hx i
    have h5 : |z i| ≤ (l:ℤ) := by
      have h6 := (norm_le_pi_norm z i).trans hz
      rw [Int.norm_eq_abs] at h6
      exact_mod_cast h6
    have := abs_le.mp h5
    simp only [Pi.add_apply]
    push_cast
    omega
  have h4 : ∀ᵐ σ ∂ν.toMeasure, (∑ x ∈ box l, ‖settled β E t R Q g x σ‖ₑ) ^ (4:ℝ) ≤
      T ^ (4:ℝ) * (∑ x ∈ box l, ‖Y (seat β E t σ x) σ‖ₑ) ^ (4:ℝ) := by
    filter_upwards [ae_high hr] with σ hσ
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), Finset.mul_sum]
    refine ENNReal.rpow_le_rpow (Finset.sum_le_sum fun x _ => ?_) (by norm_num)
    let y := seat β E t σ x
    have h5 : t ≤ height β 0 (amplitude E.p σ) y := (hσ x).1
    change ‖bulk β E R Q g y σ‖ₑ ≤ T * ‖height β 0 (amplitude E.p σ) y * bulk β E R Q g y σ‖ₑ
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by positivity),
      abs_mul, abs_of_nonneg (ht.le.trans h5), ← mul_assoc]
    refine ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (abs_nonneg _) ?_)
    rw [← div_eq_inv_mul]
    exact (one_le_div ht).mpr h5
  refine (lintegral_mono_ae h4).trans ?_
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)]
  refine (mul_le_mul_right h3 _).trans (le_of_eq ?_)
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell
end

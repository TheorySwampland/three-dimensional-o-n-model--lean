module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Trial.Screen

/-! For a height event only the ordered lattice steps are inspected.
The clock variables can be integrated first. This gives the linear
Cauchy–Schwarz test of `returnmark/step.md` for each word, without any
division by its mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Trial

open MeasureTheory
open scoped ENNReal

variable {c C : ℝ} {p t s : ℝ≥0∞}

/-- The inequality obtained by integrating `(c Z - 2 C)² ≥ 0`. The inputs
are the mass, the first time moment and the second time moment. -/
def SquareBound (c C : ℝ) (p t s : ℝ≥0∞) : Prop :=
  ENNReal.ofReal (4 * c * C) * t ≤
    ENNReal.ofReal (c ^ 2) * s + ENNReal.ofReal (4 * C ^ 2) * p

namespace SquareBound

theorem mul (h : SquareBound c C p t s) (r : ℝ≥0∞) :
    SquareBound c C (r * p) (r * t) (r * s) := by
  unfold SquareBound
  rw [mul_left_comm, mul_left_comm _ r s, mul_left_comm _ r p, ← mul_add]
  exact mul_le_mul_right h r

theorem point (hc : 0 ≤ c) (hC : 0 ≤ C) (z : ℝ) (p : ℝ≥0∞) :
    SquareBound c C p (p * ENNReal.ofReal z) (p * ENNReal.ofReal (z ^ 2)) := by
  have h : SquareBound c C 1 (ENNReal.ofReal z) (ENNReal.ofReal (z ^ 2)) := by
    unfold SquareBound
    rw [mul_one, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (sq_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith only [sq_nonneg (c * z - 2 * C)])
  simpa only [mul_one] using h.mul p

variable {W : Type*} {P T S : W → ℝ≥0∞}

theorem series (h : ∀ w, SquareBound c C (P w) (T w) (S w)) :
    SquareBound c C (∑' w, P w) (∑' w, T w) (∑' w, S w) := by
  unfold SquareBound
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
  exact tsum_le_tsum h

theorem average [MeasurableSpace W] {μ : Measure W}
    (hp : AEMeasurable P μ) (h : ∀ᵐ w ∂μ, SquareBound c C (P w) (T w) (S w)) :
    SquareBound c C (∫⁻ w, P w ∂μ) (∫⁻ w, T w ∂μ) (∫⁻ w, S w ∂μ) := by
  have hm : AEMeasurable (fun w => ENNReal.ofReal (4 * C ^ 2) * P w) μ :=
    aemeasurable_const.mul hp
  unfold SquareBound
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_right' _ hm]
  exact lintegral_mono_ae h

end SquareBound

/-- A first and second moment on the original, undivided mass. `t₁` is the
marked contribution of successful trials, `t₀` that of failures. Only the
second moment of the *whole* trial is needed. -/
theorem rejected_mass {p₀ t₁ t₀ : ℝ≥0∞}
    (hc : 0 < c) (hC : 0 < C) (hf : p ≠ ∞) (hp : p₀ ≤ p)
    (h₁ : ENNReal.ofReal c * p ≤ t₁ + t₀)
    (h₂ : s ≤ ENNReal.ofReal C * p)
    (h₃ : t₁ ≤ ENNReal.ofReal (c / 2) * p)
    (h : SquareBound c C p₀ t₀ s) :
    c ^ 2 / (4 * C) * p.toReal ≤ p₀.toReal := by
  have h₄ : ENNReal.ofReal (4 * c * C) * (ENNReal.ofReal c * p) ≤
      ENNReal.ofReal (4 * c * C) * (ENNReal.ofReal (c / 2) * p) +
      (ENNReal.ofReal (c ^ 2) * (ENNReal.ofReal C * p) +
        ENNReal.ofReal (4 * C ^ 2) * p₀) := by
    refine (mul_le_mul_right h₁ _).trans ?_
    rw [mul_add]
    exact add_le_add (mul_le_mul_right h₃ _) (h.trans
      (add_le_add_left (mul_le_mul_right h₂ _) _))
  have hf₀ : p₀ ≠ ∞ := ne_top_of_le_ne_top hf hp
  have hr := ENNReal.toReal_mono (by finiteness) h₄
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)] at hr
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le, ENNReal.toReal_ofReal hC.le,
    ENNReal.toReal_ofReal (show 0 ≤ 4 * c * C by positivity),
    ENNReal.toReal_ofReal (show 0 ≤ 4 * C ^ 2 by positivity),
    ENNReal.toReal_ofReal (sq_nonneg c), ENNReal.toReal_ofReal (half_pos hc).le] at hr
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hC
  linarith only [hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Trial
end

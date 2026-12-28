module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Turn an averaged small error and a spatial moment into a
moment of their sum. The error term needs only a uniform bound and
a first moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing

open MeasureTheory

namespace Round

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {Y S Z : X → ℝ} {C M : ℝ} {p : ℕ}

private theorem sum_bound {y z s : ℝ} (hc : 0 ≤ C) (hy : 0 ≤ y)
    (hs : 0 ≤ s) (hz : 0 ≤ z) (h : y ≤ C*(s+z)) (p : ℕ) :
    y^p ≤ (2*C)^p * (s^p+z^p) := by
  rcases le_total s z with h'|h'
  · refine (pow_le_pow_left₀ hy (h.trans (show C*(s+z) ≤ 2*C*z from ?_)) p).trans ?_
    · nlinarith only [mul_le_mul_of_nonneg_left h' hc]
    · rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  refine (pow_le_pow_left₀ hy (h.trans (show C*(s+z) ≤ 2*C*s from ?_)) p).trans ?_
  · nlinarith only [mul_le_mul_of_nonneg_left h' hc]
  · rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

private theorem bounded (hp : 1 ≤ p) (hc : 0 ≤ C) (hz : Continuous Z)
    (hz' : ∀ x, 0 ≤ Z x) (hu : ∀ x, Z x ≤ C)
    (hi : (∫ x, Z x ∂μ) ≤ C * M^p) :
    (∫ x, Z x ^ p ∂μ) ≤ (C*M)^p := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  have he : (∫ x, Z x ^ (n+1) ∂μ) ≤ ∫ x, C^n * Z x ∂μ := by
    apply integral_mono ((hz.pow _).integrable_of_hasCompactSupport (.of_compactSpace _))
      ((hz.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _)
    intro x
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hz' x) (hu x) n) (hz' x)
  rw [integral_const_mul] at he
  exact (he.trans (mul_le_mul_of_nonneg_left hi (by positivity))).trans_eq
    (by rw [mul_pow,pow_succ C, mul_assoc])

theorem joint (hp : 1 ≤ p) (hc : 0 ≤ C) (hm : 0 ≤ M)
    (hy : Continuous Y) (hs : Continuous S) (hz : Continuous Z)
    (hy' : ∀ x, 0 ≤ Y x) (hs' : ∀ x, 0 ≤ S x) (hz' : ∀ x, 0 ≤ Z x)
    (h : ∀ x, Y x ≤ C * (S x + Z x)) (hu : ∀ x, Z x ≤ C)
    (hs₁ : (∫ x, S x ^ p ∂μ) ≤ (C*M)^p)
    (hz₁ : (∫ x, Z x ∂μ) ≤ C * M^p) :
    (∫ x, Y x ^ p ∂μ) ≤ (4*C^2*M)^p := by
  have hi (W : X → ℝ) (hw : Continuous W) : Integrable (fun x => W x ^ p) μ :=
    (hw.pow _).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₁ := bounded hp hc hz hz' hu hz₁
  have h₂ : (∫ x, Y x ^ p ∂μ) ≤ ∫ x, (2*C)^p * (S x ^ p + Z x ^ p) ∂μ :=
    integral_mono (hi Y hy) (((hi S hs).add (hi Z hz)).const_mul _)
      (fun x => sum_bound hc (hy' x) (hs' x) (hz' x) (h x) p)
  rw [integral_const_mul,integral_add (hi S hs) (hi Z hz)] at h₂
  refine h₂.trans ((mul_le_mul_of_nonneg_left (add_le_add hs₁ h₁)
    (by positivity : 0 ≤ (2*C)^p)).trans ?_)
  rw [← two_mul,show 4*C^2*M = 2*C*(2*(C*M)) by ring,mul_pow (2*C) (2*(C*M)),mul_pow (2:ℝ) (C*M)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (le_self_pow₀ one_le_two (Nat.ne_of_gt hp)) (by positivity)) (by positivity)

end Round

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing
end

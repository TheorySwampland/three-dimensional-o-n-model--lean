module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Window

/-! Taking the positive-field limit after a quadratic estimate on the
outer part of the root time. That estimate may contain the full
charge-two row on its right. No uniform integrability of the loop
durations is needed in taking the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine

open Filter StatisticalMechanics NonGaussian
open PhaseDiagram.Threshold (Side Cube project)
open Current.Field Trail
open scoped Topology

variable {h : ℝ}

def response (L : Side) (h : ℝ) := h * magnet h * ∑ z, periodicSine L h z

def inner (L : Side) (h : ℝ) (s : ℕ) :=
  h * magnet h * ∑ y ∈ box s, periodicSine L h (project L y)

def outer (L : Side) (hh : 0 ≤ h) (s : ℕ) :=
  h * magnet h * outside L hh s / Fintype.card (Cube L)

def squareTime (L : Side) (hh : 0 ≤ h) :=
  h * magnet h * expectation (rotor L hh) (clock (Cube L) ^ 2) / Fintype.card (Cube L)

theorem split_le (hh : 0 < h) (s : ℕ) (L : Side) :
    2 * response L h ≤ 2 * inner L h s + 2 * outer L hh.le s + squareTime L hh.le := by
  have hn : 0 < (Fintype.card (Cube L) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hs := mul_le_mul_of_nonneg_left (periodic_window hh.le s L)
    (mul_pos hh (magnet_pos hh)).le
  apply le_of_mul_le_mul_left _ hn
  unfold response inner outer squareTime
  rw [mul_add,mul_add,mul_div_cancel₀ _ hn.ne',mul_left_comm _ 2 (h * magnet h *
    outside L hh.le s / _),mul_div_cancel₀ _ hn.ne']
  linarith only [hs]

theorem response_nonneg (hh : 0 < h) (L : Side) : 0 ≤ response L h :=
  mul_nonneg (mul_pos hh (magnet_pos hh)).le
    (Finset.sum_nonneg fun z _ => periodic_sine_nonneg hh.le z)

theorem absorb {X Y F R C A U : ℝ} (hx : 0 ≤ X) (hc : 0 ≤ C)
    (hs : 2 * X ≤ 2 * Y + 2 * R + F)
    (hf : F ≤ A * U^2) (hr : R^2 ≤ C * U^2 * (U^2 + X)) :
    X ≤ 2 * Y + (2 * C + 1 + A) * U^2 := by
  have h₁ : 0 ≤ C * U^2 + (U^2+X)/4 := by positivity
  have h₂ : R^2 ≤ (C * U^2 + (U^2+X)/4)^2 := by
    linarith only [hr,sq_nonneg (C * U^2 - (U^2+X)/4)]
  have h₃ := le_of_sq_le_sq h₂ h₁
  linarith only [hs,hf,h₃,sq_nonneg U,hx]

theorem row_le {A C : ℝ} (hh : 0 < h) (s : ℕ) (hc : 0 ≤ C)
    (hf : ∀ᶠ L in atTop, squareTime L hh.le ≤ A * harmonic h ^ 2)
    (hr : ∀ᶠ L in atTop, outer L hh.le s ^ 2 ≤
      C * harmonic h ^ 2 * (harmonic h ^ 2 + response L h)) :
    h * magnet h * (∑' x, sine h x) ≤
      2 * (h * magnet h * ∑ y ∈ box s, sine h y) + (2*C+1+A) * harmonic h ^ 2 := by
  have hx := (sine_sum hh).2.const_mul (h * magnet h)
  have hy := (tendsto_finsetSum (box s) fun y _ => sine_limit hh y).const_mul (h * magnet h)
  refine le_of_tendsto_of_tendsto hx ((hy.const_mul 2).add_const _) ?_
  filter_upwards [hf,hr] with L h₁ h₂
  exact absorb (response_nonneg hh L) hc (split_le hh s L) h₁ h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine
end

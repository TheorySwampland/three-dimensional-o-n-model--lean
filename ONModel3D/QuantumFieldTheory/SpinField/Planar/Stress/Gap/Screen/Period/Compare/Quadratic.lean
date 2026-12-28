module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Comparing expectations through two translated squares -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period.Compare

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open MeasureTheory

variable {V : Type} [Fintype V] {W G : (V → Circle) → ℝ}

private theorem average_square (hW : Continuous W) (hp : ∀ z, 0 < W z)
    (hG : Continuous G) (t : ℝ) :
    Twist.average W (fun z => (G z + t)^2) =
      Twist.average W (fun z => G z ^ 2) + 2*t * Twist.average W G + t^2 := by
  have h₁ : Integrable (fun z => G z ^ 2 * W z) (XY.product V) := ((hG.pow 2).mul hW).integrable_of_hasCompactSupport
    (μ := XY.product V) (.of_compactSpace _)
  have h₂ : Integrable (fun z => G z * W z) (XY.product V) := (hG.mul hW).integrable_of_hasCompactSupport
    (μ := XY.product V) (.of_compactSpace _)
  have h₃ := hW.integrable_of_hasCompactSupport (μ := XY.product V) (.of_compactSpace _)
  have ht := (Twist.total_pos hW hp).ne'
  have he (z) : (G z + t)^2 * W z =
      (G z ^ 2 * W z + 2*t * (G z * W z)) + t^2 * W z := by ring
  unfold Twist.average
  simp_rw [he]
  have hi : Integrable (fun z => G z ^ 2 * W z + 2*t * (G z * W z)) (XY.product V) :=
    h₁.add (h₂.const_mul (2*t))
  rw [integral_add hi (h₃.const_mul (t^2)),
    integral_add h₁ (h₂.const_mul (2*t)), integral_const_mul, integral_const_mul]
  rw [add_div,add_div,mul_div_assoc,mul_div_cancel_right₀ _ ht]

private theorem integral_square (ν : ProbabilityMeasure (SpinConfiguration 2))
    {F : Observable} (hF : Continuous F) (t : ℝ) :
    (∫ σ, (F σ + t)^2 ∂ν.toMeasure) =
      (∫ σ, F σ ^ 2 ∂ν.toMeasure) + 2*t * (∫ σ, F σ ∂ν.toMeasure) + t^2 := by
  have h₁ : Integrable (fun σ => F σ ^ 2) ν.toMeasure := (hF.pow 2).integrable_of_hasCompactSupport (μ := ν.toMeasure) (.of_compactSpace _)
  have h₂ := hF.integrable_of_hasCompactSupport (μ := ν.toMeasure) (.of_compactSpace _)
  have he (σ) : (F σ + t)^2 = F σ ^ 2 + 2*t * F σ + t^2 := by ring
  simp_rw [he]
  have hi : Integrable (fun σ => F σ ^ 2 + 2*t * F σ) ν.toMeasure := h₁.add (h₂.const_mul (2*t))
  rw [integral_add hi (integrable_const (t^2)),
    integral_add h₁ (h₂.const_mul (2*t)),integral_const_mul,integral_const,probReal_univ,one_smul]

private theorem translated_squares {a b c A B D C : ℝ} (hc : 1 < C)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h₁ : ∀ t : ℝ, A + 2*t*a + t^2 ≤ C * (D + 2*t*c + t^2))
    (h₂ : ∀ t : ℝ, B + 2*t*b + t^2 ≤ C * (D + 2*t*c + t^2)) :
    |a-b|^2 ≤ 4 * (C-1) * C * D := by
  let t := (a-b)/(2*(C-1))
  have hp := sub_pos.mpr hc
  have he : 2*(C-1)*t = a-b := mul_div_cancel₀ _ (by positivity)
  have hh : t * (a-b) ≤ C * D + (C-1)*t^2 := by
    linarith only [h₁ t, h₂ (-t), ha, hb]
  rw [sq_abs,← he]
  rw [← he] at hh
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 4*(C-1) by positivity)]

/-- The two laws may have arbitrary dependence outside the observed box.
Only domination on nonnegative functions of that box is needed. -/
theorem square_bound (ν ρ : ProbabilityMeasure (SpinConfiguration 2))
    {F : Observable} {C : ℝ} (hc : 1 < C) (hW : Continuous W) (hp : ∀ z, 0 < W z)
    (hG : Continuous G) (hF : Continuous F)
    (h₁ : ∀ t : ℝ, Twist.average W (fun z => (G z + t)^2) ≤
      C * ∫ σ, (F σ + t)^2 ∂ρ.toMeasure)
    (h₂ : ∀ t : ℝ, (∫ σ, (F σ + t)^2 ∂ν.toMeasure) ≤
      C * ∫ σ, (F σ + t)^2 ∂ρ.toMeasure) :
    |Twist.average W G - ∫ σ, F σ ∂ν.toMeasure|^2 ≤
      4 * (C-1) * C * ∫ σ, F σ ^ 2 ∂ρ.toMeasure := by
  have hs : 0 ≤ Twist.average W (fun z => G z ^ 2) :=
    div_nonneg (integral_nonneg fun z => mul_nonneg (sq_nonneg _) (hp z).le)
      (Twist.total_pos hW hp).le
  refine translated_squares hc hs (B := ∫ σ, F σ ^ 2 ∂ν.toMeasure)
    (c := ∫ σ, F σ ∂ρ.toMeasure) (integral_nonneg fun _ => sq_nonneg _) ?_ ?_
  · intro t
    simpa only [average_square hW hp hG,integral_square ρ hF] using h₁ t
  · intro t
    simpa only [integral_square ν hF,integral_square ρ hF] using h₂ t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period.Compare
end

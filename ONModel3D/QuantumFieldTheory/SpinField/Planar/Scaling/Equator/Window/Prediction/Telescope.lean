module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Update
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The linear term vanishes exactly, leaving a quadratic cost for each report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction

open StatisticalMechanics.FixedCenter.Five.Heat
open MeasureTheory hiding pdf

variable {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W W' : Ω → ι → ℝ}
    {X Y : Ω → ℝ} {A B : ℝ}

private theorem integrate_power (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hx : Test X A) (hy : Test Y B) {a M Q : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hc : (∫ ω, X ω ^ 15 * Y ω ∂μ) = 0)
    (hx' : (∫ ω, |X ω| ^ 16 ∂μ) ≤ M)
    (hy' : (∫ ω, |Y ω| ^ 16 ∂μ) ≤ a^16 * (Q*M)) :
    (∫ ω, |X ω + Y ω| ^ 16 ∂μ) ≤
      (∫ ω, |X ω| ^ 16 ∂μ) + tailMass * (1+Q) * a^2 * M := by
  have h₀ := hx.abs.pow 16
  have h₁ := ((hx.pow 15).mul hy).const_mul 16
  have h₂ := (hy.abs.pow 16).div (a^16)
  have h₃ := (h₀.add h₂).const_mul (tailMass*a^2)
  have ht := integral_mono (((hx.add hy).abs.pow 16).integrable μ)
    (((h₀.add h₁).add h₃).integrable μ) (fun ω => power_step ha ha' (X ω) (Y ω))
  rw [integral_add ((h₀.add h₁).integrable μ) (h₃.integrable μ),
    integral_add (h₀.integrable μ) (h₁.integrable μ), integral_const_mul, hc, mul_zero, add_zero,
    integral_const_mul, integral_add (h₀.integrable μ) (h₂.integrable μ), integral_div] at ht
  refine ht.trans (add_le_add le_rfl ?_)
  have hh := (div_le_iff₀' (pow_pos ha 16)).mpr hy'
  refine (mul_le_mul_of_nonneg_left (add_le_add hx' hh)
    (mul_nonneg tailMass_nonneg (sq_nonneg a))).trans_eq ?_
  ring

def increment (μ : Measure Ω) (W W' : Ω → ι → ℝ) (X : Ω → ℝ) :=
  ∫ z, |mean μ W' X z - mean μ W X z| ^ 16 ∂observed μ W' 1

theorem Update.telescope {i : ι} {S : Ω → ℝ} {b a M Q : ℝ}
    (u : Update W W' i S b) (h : Test X A)
    (ha : 0 < a) (ha' : a ≤ 1) (hx : moment μ W X 16 ≤ M)
    (hy : increment μ W W' X ≤ a^16 * (Q*M)) :
    moment μ W' X 16 ≤ moment μ W X 16 + tailMass * (1+Q) * a^2 * M := by
  have := probability_observed μ u.after 1
  have hf := h.forecast μ u.before
  have hg := h.forecast μ u.after
  have ht := integrate_power (observed μ W' 1) hf (hg.sub hf) ha ha' (u.cancel μ h)
    ((u.mean_pow μ h 16).le.trans hx) hy
  simp only [show ∀ x y : ℝ, x + (y - x) = y from fun _ _ => by ring] at ht
  rwa [u.mean_pow μ h 16] at ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction
end

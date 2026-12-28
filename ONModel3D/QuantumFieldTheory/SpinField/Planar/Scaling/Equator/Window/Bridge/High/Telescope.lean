module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.High.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Update
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fresh Gaussian coordinate has zero linear contribution to
the change of any even posterior moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.High

open Window.Prediction StatisticalMechanics.FixedCenter.Five.Heat
open MeasureTheory hiding pdf

variable {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W W' : Ω → ι → ℝ}
    {X Y : Ω → ℝ} {A B : ℝ} {n : ℕ}

private theorem integrate_power (hn : 0 < n) (he : Even n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hx : Test X A) (hy : Test Y B) {a M Q : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hc : (∫ ω, X ω ^ (n-1) * Y ω ∂μ) = 0)
    (hx' : (∫ ω, |X ω| ^ n ∂μ) ≤ M)
    (hy' : (∫ ω, |Y ω| ^ n ∂μ) ≤ a^n * (Q*M)) :
    (∫ ω, |X ω + Y ω| ^ n ∂μ) ≤
      (∫ ω, |X ω| ^ n ∂μ) + tail n * (1+Q) * a^2 * M := by
  have h₀ := hx.abs.pow n
  have h₁ := ((hx.pow (n-1)).mul hy).const_mul (n:ℝ)
  have h₂ := (hy.abs.pow n).div (a^n)
  have h₃ := (h₀.add h₂).const_mul (tail n*a^2)
  have ht := integral_mono (((hx.add hy).abs.pow n).integrable μ)
    (((h₀.add h₁).add h₃).integrable μ) (fun ω => High.power_step hn he ha ha' (X ω) (Y ω))
  rw [integral_add ((h₀.add h₁).integrable μ) (h₃.integrable μ),
    integral_add (h₀.integrable μ) (h₁.integrable μ),integral_const_mul,hc,mul_zero,add_zero,
    integral_const_mul,integral_add (h₀.integrable μ) (h₂.integrable μ),integral_div] at ht
  refine ht.trans (add_le_add le_rfl ?_)
  have hh := (div_le_iff₀' (pow_pos ha n)).mpr hy'
  refine (mul_le_mul_of_nonneg_left (add_le_add hx' hh)
    (mul_nonneg (tail_nonneg n) (sq_nonneg a))).trans_eq ?_
  ring

def delta (n : ℕ) (μ : Measure Ω) (W W' : Ω → ι → ℝ) (X : Ω → ℝ) :=
  ∫ z, |mean μ W' X z - mean μ W X z| ^ n ∂observed μ W' 1

theorem telescope (hn : 0 < n) (he : Even n) {i : ι} {S : Ω → ℝ} {b a M Q : ℝ}
    (u : Update W W' i S b) (h : Test X A)
    (ha : 0 < a) (ha' : a ≤ 1) (hx : moment μ W X n ≤ M)
    (hy : delta n μ W W' X ≤ a^n * (Q*M)) :
    moment μ W' X n ≤ moment μ W X n + tail n * (1+Q) * a^2 * M := by
  have := probability_observed μ u.after 1
  have hf := h.forecast μ u.before
  have hg := h.forecast μ u.after
  have hc : (∫ z, mean μ W X z ^ (n-1) *
      (mean μ W' X z - mean μ W X z) ∂observed μ W' 1) = 0 := by
    have hp := hf.pow (n-1)
    simp only [mul_sub]
    rw [integral_sub (hp.prod _ hg) (hp.prod _ hf),
      u.cross μ h hp ((ignore_mean μ u.before u.old X).pow _),sub_self]
  have ht := integrate_power hn he (observed μ W' 1) hf (hg.sub hf) ha ha' hc
    ((u.mean_pow μ h n).le.trans hx) hy
  simp only [show ∀ x y : ℝ, x + (y - x) = y from fun _ _ => by ring] at ht
  rwa [u.mean_pow μ h n] at ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.High
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Comparison
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A logarithmic shell fits inside the positive source for all
large intensities. Its exponential loss balances the inverse square
of the magnetic scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open scoped Topology

private def shellRadius (c L : ℝ) : ℝ := (2 / c) * log L

private theorem shell_loss {c L : ℝ} (hc : 0 < c) (hL : 0 < L) :
    exp (-c * shellRadius c L) = 1 / L ^ 2 := by
  have he : -c * shellRadius c L = -(2 * log L) := by
    unfold shellRadius
    field_simp
  rw [he, exp_neg, two_mul, exp_add, exp_log hL, ← sq, one_div]

private theorem shell_power (c : ℝ) (N : ℕ) :
    Tendsto (fun L => shellRadius c L ^ N / L) atTop (𝓝 0) := by
  have h : Tendsto (fun L => log L ^ N / L) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 N one_ne_zero
  simpa only [shellRadius, mul_pow, mul_div_assoc, mul_zero] using h.const_mul ((2 / c) ^ N)

variable {K : ℝ → Point 2 → ℝ} {g : Point 2 → ℝ} {d U C c η b R₀ : ℝ} {N : ℕ}

theorem large_of_comparison (hd : 0 < d) (hC : 0 ≤ C) (hc : 0 < c) (hη : η ∈ Ioc 0 1)
    (hb : 0 < b) (hg : Flat g U C c η) (hm : ∀ᶠ T in atTop, Measurable (K T))
    (h : ∀ᶠ T in atTop, ∀ R ≥ R₀, R ≤ b * T ^ (1 / d) →
      Comparison (localKernel (T ^ (1 / d)) (K T)) g (T ^ (1 / d)) R C c η N) :
    Tendsto (fun T : ℝ => sourceIntegral U K T - (∫ x, flatPair U g x) * T ^ (1 / d))
      atTop (𝓝 0) := by
  have hl := tendsto_rpow_atTop (one_div_pos.mpr hd)
  have hr : Tendsto (shellRadius c) atTop atTop :=
    tendsto_log_atTop.const_mul_atTop (by positivity)
  have hs : ∀ᶠ L in atTop, shellRadius c L ≤ b * L := by
    filter_upwards [(shell_power c 1).eventually_le_const hb, eventually_gt_atTop (0 : ℝ)]
      with L hu hL
    rw [pow_one] at hu
    exact (div_le_iff₀ hL).mp hu
  have he := ((shell_power c (N + 6)).comp hl).const_mul (2 * C)
  rw [mul_zero] at he
  refine strong_source_limit hd hC hc hη.1 hg hm he ?_
  filter_upwards [hl.eventually_gt_atTop 0, (hr.comp hl).eventually_ge_atTop R₀,
    (hr.comp hl).eventually_ge_atTop 1, hl.eventually hs, h] with T hL hR hr₁ hT h'
  exact (h' _ hR hT).change hg hL hr₁ hC hc hη.2 (shell_loss hc hL)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source
end

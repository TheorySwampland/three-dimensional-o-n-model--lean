module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Control
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose the matching tolerance and the quadratic factor
before fixing the cell width. Smaller choices are valid throughout. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval

variable {η ρ r C s₀ : ℝ}

theorem target (hη : 0 < η) (hρ : 0 < ρ) :
    ∃ τ₀ > (0:ℝ), ∃ γ₀ ∈ Set.Ioc (0:ℝ) (1/4), ∀ τ γ, τ ≤ τ₀ → γ ≤ γ₀ →
      Real.sqrt γ ≤ ρ ∧ Real.sqrt γ * 2 + Real.sqrt (2*τ) ≤ η := by
  let a := min (1/2) (min ρ (η/4))
  have ha : 0 < a := lt_min (by norm_num) (lt_min hρ (div_pos hη (by norm_num)))
  have ha' : a^2 ≤ 1/4 := (pow_le_pow_left₀ ha.le (min_le_left _ _) 2).trans_eq (by norm_num)
  refine ⟨(η/2)^2/2,half_pos (sq_pos_of_pos (half_pos hη)),a^2,
    ⟨sq_pos_of_pos ha,ha'⟩,fun τ γ hτ hγ => ?_⟩
  have hg : Real.sqrt γ ≤ a := (Real.sqrt_le_sqrt hγ).trans_eq (Real.sqrt_sq ha.le)
  have hs := hg.trans (min_le_right _ _)
  have ht : 2 * τ ≤ (η/2)^2 := by linarith
  have hm := (Real.sqrt_le_sqrt ht).trans_eq (Real.sqrt_sq (half_pos hη).le)
  exact ⟨hs.trans (min_le_left _ _),by linarith [hs.trans (min_le_right _ _)]⟩

theorem tolerance (hs₀ : 0 < s₀) (hr : 0 < r) (hC : 0 ≤ C) :
    ∃ τ₀ > (0:ℝ), ∃ γ₀ ∈ Set.Ioc (0:ℝ) (1/4), ∀ τ γ, τ ≤ τ₀ → γ ≤ γ₀ →
      C * Real.sqrt (2*τ) < r/8 ∧ C * Real.sqrt γ * (2/s₀) ≤ 1/16 := by
  obtain ⟨η,hη,he⟩ := exists_pos_mul_lt (div_pos hr (by norm_num : (0:ℝ) < 8)) C
  obtain ⟨ρ,hρ,hp⟩ := exists_pos_mul_lt (show (0:ℝ) < 1/16 by norm_num) (C*(2/s₀))
  obtain ⟨u,hu,v,hv,h⟩ := target hη hρ
  refine ⟨u,hu,v,hv,fun τ γ hτ hγ => ?_⟩
  obtain ⟨hg,ht⟩ := h τ γ hτ hγ
  have ht' := (le_add_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg γ) zero_le_two)).trans ht
  refine ⟨(mul_le_mul_of_nonneg_left ht' hC).trans_lt he,?_⟩
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_left hg (mul_nonneg hC (div_nonneg zero_le_two hs₀.le))).trans hp.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval

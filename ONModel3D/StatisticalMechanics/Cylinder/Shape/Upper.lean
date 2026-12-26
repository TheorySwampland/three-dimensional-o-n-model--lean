module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Remainder
import Mathlib.Tactic

/-! An upper bound on the heat trace from pressure alone, before using any information on the stationary magnetization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Filter Real
open scoped Topology

variable {N L : ℕ+} {β ρ p c : ℝ} {r : ℕ}

theorem Pressure.H_le (h : Pressure N β ρ p c) (hβ : 0 ≤ β) (hρ : 0 < ρ) :
    ∃ K : ℝ, ∀ r : ℕ, 0 < r → ∀ᶠ L in widths, H N L β r ≤ basic N L r + K := by
  obtain ⟨A,hA⟩ := h.bounded hβ hρ
  refine ⟨3 * A + d N * Real.log 2, fun r hr => ?_⟩
  filter_upwards [hA r hr, hA (2*r) (by positivity), even] with L h₁ h₂ hL
  rw [basic_double N L hr, Nat.cast_mul, Nat.cast_ofNat] at h₂
  linarith only [(abs_le.mp h₁).2, (abs_le.mp h₂).1, H_double N hβ hL hr]

theorem Pressure.theta_le (h : Pressure N β ρ p c) (hβ : 0 ≤ β) (hρ : 0 < ρ) :
    ∃ K : ℝ, 0 < K ∧ ∀ r : ℕ, 0 < r → ∀ᶠ L in widths,
      theta N L β r ≤ K * (L.val : ℝ) ^ d N := by
  obtain ⟨A,hA⟩ := h.H_le hβ hρ
  refine ⟨Real.exp A, Real.exp_pos _, fun r hr => ?_⟩
  filter_upwards [hA r hr, even] with L ha hL
  have hp := width_pos L
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hu := Real.log_le_log (by positivity : 0 < (L.val:ℝ) / r)
    (div_le_self hp.le hr')
  have hz := mul_le_mul_of_nonneg_left hu (d_nonneg N)
  rw [Real.rpow_def_of_pos hp, ← Real.exp_add, ← Real.exp_log (theta_pos N hβ hL hr),
    Real.exp_le_exp]
  unfold basic H at ha
  linarith only [ha,hz]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end

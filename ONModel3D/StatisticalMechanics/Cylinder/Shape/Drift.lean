module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Relative
import Mathlib.Tactic

/-! The time doubling inequality and the weak lower bound force the aspect-linear error to vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Filter Real
open scoped Topology

variable {N L : ℕ+} {β ρ p c : ℝ} {r : ℕ}

theorem Relative.upper (h : Relative N β ρ) (hβ : 0 ≤ β) (hρ : 0 < ρ) :
    ∃ K : ℝ, ∀ r : ℕ, 0 < r → ∀ᶠ L in widths, r * drift N L β ρ ≤ K := by
  obtain ⟨A,hA⟩ := h.bounded hβ hρ
  refine ⟨2*A + d N * Real.log 2, fun r hr => ?_⟩
  filter_upwards [hA r hr, hA (2*r) (by positivity), even] with L h₁ h₂ hL
  rw [basic_double N L hr, Nat.cast_mul, Nat.cast_ofNat] at h₂
  linarith only [(abs_le.mp h₁).2, (abs_le.mp h₂).1, H_double N hβ hL hr]

theorem Relative.theta_le (h : Relative N β ρ) (hβ : 0 ≤ β) (hρ : 0 < ρ) :
    ∃ K : ℝ, ∀ r : ℕ, 0 < r → ∀ᶠ L in widths, theta N L β r ≤ K * (L.val : ℝ) ^ d N := by
  obtain ⟨A,hA⟩ := h.bounded hβ hρ
  obtain ⟨B,hB⟩ := h.upper hβ hρ
  refine ⟨Real.exp (A+B), fun r hr => ?_⟩
  filter_upwards [hA r hr, hB r hr, even] with L h₁ h₂ hL
  have hp := width_pos L
  have hu := Real.log_le_log (by positivity : 0 < (L.val:ℝ) / r)
    (div_le_self hp.le (by exact_mod_cast hr))
  have hd := mul_le_mul_of_nonneg_left hu (d_nonneg N)
  rw [Real.rpow_def_of_pos (width_pos L), ← Real.exp_add,
    ← Real.exp_log (theta_pos N hβ hL hr), Real.exp_le_exp]
  unfold basic H at h₁
  linarith only [hd,(abs_le.mp h₁).2,h₂]

theorem Relative.drift_limit (h : Relative N β ρ) (hβ : 0 ≤ β) (hρ : 0 < ρ)
    (hlo : Lower N β) : Tendsto (fun L => drift N L β ρ) widths (𝓝 0) := by
  obtain ⟨A,hA⟩ := h.bounded hβ hρ
  obtain ⟨K,hK⟩ := h.upper hβ hρ
  obtain ⟨M,hM⟩ := hlo
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨r,hr⟩ := exists_nat_gt (max 0 (max K (A+M) / ε))
  have hp : 0 < (r : ℝ) := lt_of_le_of_lt (le_max_left _ _) hr
  have hq := (div_lt_iff₀ hε).mp (lt_of_le_of_lt (le_max_right _ _) hr)
  obtain ⟨hu,hv⟩ := max_lt_iff.mp hq
  have hr' := Nat.cast_pos.mp hp
  filter_upwards [hA r hr',hK r hr',hM r hr'] with L ha hk hm
  change basic N L r - M ≤ H N L β r at hm
  rw [Real.dist_eq, sub_zero]
  apply lt_of_mul_lt_mul_left _ hp.le
  rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp]
  exact abs_lt.mpr ⟨by linarith only [(abs_le.mp ha).2,hm,hv],hk.trans_lt hu⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end

module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Remainder
import Mathlib.Tactic

/-! Taking the time direction first. A fixed large aspect ratio controls the difference of the axial pressure from its limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Filter Real
open scoped Topology

variable {N L : ℕ+} {β ρ p c : ℝ} {r : ℕ}

theorem Pressure.axial_bound (h : Pressure N β ρ p c) (hβ : 0 ≤ β) (hρ : 0 < ρ)
    (hlo : Lower N β) :
    ∃ K : ℝ, ∀ r : ℕ, 0 < r → ∀ᶠ L in widths,
      |(r:ℝ) * (C N L β p - d N * c)| ≤ K := by
  obtain ⟨A,hA⟩ := h.bounded hβ hρ
  obtain ⟨M,hM⟩ := hlo
  refine ⟨max (2*A + d N * Real.log 2) (A+M), fun r hr => ?_⟩
  filter_upwards [hA r hr, hA (2*r) (by positivity), hM r hr, even] with L h₁ h₂ hl hL
  change basic N L r - M ≤ H N L β r at hl
  rw [basic_double N L hr, Nat.cast_mul, Nat.cast_ofNat] at h₂
  have hu := H_double N hβ hL hr
  refine abs_le.mpr ⟨?_, ?_⟩
  · exact (neg_le_neg (le_max_left _ _)).trans (by
      linarith only [(abs_le.mp h₁).2, (abs_le.mp h₂).1, hu])
  exact le_trans (by linarith only [(abs_le.mp h₁).2, hl]) (le_max_right _ _)

theorem Pressure.axial (h : Pressure N β ρ p c) (hβ : 0 ≤ β) (hρ : 0 < ρ)
    (hlo : Lower N β) :
    Tendsto (fun L => C N L β p) widths (𝓝 (d N * c)) := by
  obtain ⟨K,hK⟩ := h.axial_bound hβ hρ hlo
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨r,hr⟩ := exists_nat_gt (max 0 (K / ε))
  have hp : 0 < (r : ℝ) := lt_of_le_of_lt (le_max_left _ _) hr
  have hq := (div_lt_iff₀ hε).mp (lt_of_le_of_lt (le_max_right _ _) hr)
  filter_upwards [hK r (Nat.cast_pos.mp hp)] with L hl
  rw [abs_mul, abs_of_pos hp] at hl
  rw [Real.dist_eq]
  exact lt_of_mul_lt_mul_left (hl.trans_lt hq) hp.le

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end

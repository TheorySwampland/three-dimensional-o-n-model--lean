module

public import ONModel3D.StatisticalMechanics.Cylinder.Angular.Limit

/-! The stationary angular overlap at aspect half-time has lower limit
at least 2^(-(N-1)/2) along the even widths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Angular

open MeasureTheory Filter
open Direction (layerMean)
open Cylinder.Frame (normal)
open Shape (widths d)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ μ : ℝ} {R j m : ℕ}

theorem bound (hβ : 0 ≤ β) (hρ : 0 < ρ) (hμ : 0 < μ) (h : Input N β ρ μ)
    (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in widths, (2:ℝ)^(-d N) - ε ≤ test N L β ρ R := by
  obtain ⟨δ,hδ,hδ',h₀⟩ := choose_radius N hρ hμ hε
  obtain ⟨p⟩ := exists_cover N hδ
  have he := (trial_limit hμ h hR p hδ').eventually_const_lt h₀
  filter_upwards [Shape.even,eventually_grid hR,h.increment δ hδ,he] with L hL hj hi ht
  have hf := p.finite hβ hρ μ hδ' hL hR hj
  have hr := mul_le_mul_of_nonneg_left hi (p.rate_nonneg hρ hδ' hL hR hj)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hμ)
  exact ht.le.trans ((sub_le_sub (sub_le_sub le_rfl hr) le_rfl).trans hf)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Angular
end

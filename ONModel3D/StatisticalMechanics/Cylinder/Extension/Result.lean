module

public import ONModel3D.StatisticalMechanics.Cylinder.Extension.Low
public import ONModel3D.StatisticalMechanics.Cylinder.Rank.Result

/-! All bounded rescaled energy windows lie in the square-root range of tensor degrees. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Extension

open Filter

variable {N d L : ℕ+} {β b B : ℝ} {R : Action N d} {p : Option Momentum}

theorem low_degree (hβ : 0 ≤ β) (hv : IsVacuumValue N L β b)
    (hR : IsType R) (hn : copies β b L R p {E : ℝ | L.val * E ≤ B} ≠ ⊥) :
    DegreeLE R (Rank.factor N (rate N β B) * Real.sqrt L.val) := by
  obtain ⟨c,hc⟩ := Casimir.exists_casimir hR
  exact Rank.degree_of_le hR hc (rate_nonneg N β B) (low hβ hv hR hc hn)

theorem coverage (hβ : 0 ≤ β) {lead : ℕ+ → ℝ}
    (hvac : ∀ L : ℕ+, Even L.val → 4 ≤ L.val → IsVacuumValue N L β (lead L)) :
    CoversLowEnergies N β lead := by
  intro B _
  refine ⟨Rank.factor N (rate N β B), Rank.factor_pos _ _, ?_⟩
  filter_upwards [eventually_ge_atTop (4 : ℕ+)] with L hL he d R hR hn
  exact low_degree hβ (hvac L he hL) hR hn

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Extension
end

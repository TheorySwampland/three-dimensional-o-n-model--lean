module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Complete
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Screen

/-! The two-label part of the interior test for the joint stop. See positive/controller.md (5) and onset/jump.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open Filter


/-- A pair of absolute constants works for every admissible choice of matrix
parameters. The number of phases may increase after choosing the observation scale. -/
theorem prepared : ∃ a ≥ 0, ∃ C ≥ 3, ∀ {κ A p δ ζ C₀ c : ℝ},
    0 < κ → κ ≤ 1 → κ ≤ c → 1 ≤ A → 2 ≤ p → Board.Fitted p →
    8 ≤ δ*p → 20 ≤ p*κ/10^5 → 0 < δ → δ ≤ 1/1000 →
    0 < ζ → ζ ≤ 1/1000 → 1 ≤ C₀ → ∀ d D l : ℝ,
      ∀ᶠ n : ℕ in atTop, Prepared n κ A p δ d D l ζ C₀ c a C := by
  obtain ⟨Y,_,hY⟩ := Board.find_allowance
  have ha : 0 ≤ √Y*2 := by positivity
  obtain ⟨C,hC,ha'⟩ := access _ ha
  obtain ⟨H,hH,hH'⟩ := Board.drift
  refine ⟨_,ha,C,hC,fun {κ A p δ ζ C₀ c} hκ hκ' hc hA hp hfit hpδ hpk hδ hδ' hζ hζ' hC₀
    d D l => ?_⟩
  have h := improve hκ hκ' hc hA hfit hp hδ hδ' d D l hζ hζ' hC₀ hY
    (show 0 ≤ C by linarith) hH.le
  filter_upwards [eventually_ge_atTop 240,start_small hκ hc,h] with n hn hn' hi
  exact prepare hκ hκ' hp hδ hpδ hpk ha hC hH.le ha' hH' hn hn' hi

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end

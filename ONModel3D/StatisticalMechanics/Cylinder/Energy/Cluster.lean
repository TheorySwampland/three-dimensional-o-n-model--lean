module

public import ONModel3D.StatisticalMechanics.Cylinder.Energy.Interval
public import ONModel3D.StatisticalMechanics.Cylinder.Energy.Count

/-! Occupation sums for the first singlet cluster and the interval
from below zero to just below the first cluster. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Energy

open Real Filter
open scoped Topology

theorem windows (m : Occupation → ℕ) (h₀ : m 0 = 1)
    (h₁ : ∀ a, charge a = 1 → m a = 0) (h₂ : ∀ a, charge a = 2 → m a = 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < π ∧
      -ε ∉ Set.range frequency ∧ 4*π - ε/2 ∉ Set.range frequency ∧
      4*π - ε ∉ Set.range frequency ∧ 4*π + ε ∉ Set.range frequency ∧
      HasSum (fun a : {a : Occupation // MatchesMomentum none a ∧
        frequency a ∈ Set.Ioo (-ε) (4*π - ε/2)} => m a.val) 1 ∧
      HasSum (fun a : {a : Occupation // MatchesMomentum none a ∧
        frequency a ∈ Set.Ioo (4*π - ε) (4*π + ε)} => m a.val) 10 ∧
      HasSum (fun a : {a : Occupation // MatchesMomentum (some 0) a ∧
        frequency a ∈ Set.Ioo (4*π - ε) (4*π + ε)} => m a.val) 2 := by
  filter_upwards [intervals] with ε hε
  obtain ⟨hp,hπ,ha,hb,hc,hd,he⟩ := hε
  exact ⟨hp,hπ,ha,hb,hc,hd,below m h₀ h₁ hp hπ,ten m h₁ h₂ he,two m h₁ h₂ he⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Energy
end

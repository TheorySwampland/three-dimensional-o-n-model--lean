module

public import ONModel3D.StatisticalMechanics.Cylinder.Count.Coordinate

/-! Frequency gaps produce a common pair of transition bands for all model multiplicities and momentum filters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Count

open Set Filter

variable {N d L : ℕ+} {β ρ c lead : ℝ} {R : Action N d} {p : Option Momentum}
variable {u v A M ε : ℝ}

theorem exp_gap (hu : u ∉ Set.range frequency) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a, δ ≤ |Real.exp (-frequency a) - Real.exp (-u)| := by
  obtain ⟨e,he,hgap⟩ := Energy.separated hu
  have h₁ : 0 < Real.exp (-u) - Real.exp (-(u + e)) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  have h₂ : 0 < Real.exp (-(u - e)) - Real.exp (-u) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  refine ⟨_, lt_min h₁ h₂, fun a => le_abs.mpr ?_⟩
  rcases le_abs.mp (hgap a) with h|h
  · right
    have hp : Real.exp (-frequency a) ≤ Real.exp (-(u + e)) :=
      Real.exp_le_exp.mpr (by linarith)
    exact (min_le_left _ _).trans (by linarith only [hp])
  left
  exact (min_le_right _ _).trans (sub_le_sub_right (Real.exp_le_exp.mpr (by linarith)) _)

theorem gap (hu : u ∉ Set.range frequency) (hv : v ∉ Set.range frequency) :
    ∃ δ : ℝ, 0 < δ ∧ δ < Real.exp (-v) ∧
      ∀ a, δ ≤ |Real.exp (-frequency a) - Real.exp (-v)| ∧
        δ ≤ |Real.exp (-frequency a) - Real.exp (-u)| := by
  obtain ⟨e,he,hu'⟩ := exp_gap hu
  obtain ⟨f,hf,hv'⟩ := exp_gap hv
  have h := Real.exp_pos (-v)
  refine ⟨min (Real.exp (-v) / 2) (min f e), lt_min (half_pos h) (lt_min hf he),
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self h), ?_⟩
  exact fun a => ⟨(min_le_right _ _).trans ((min_le_left _ _).trans (hv' a)),
    (min_le_right _ _).trans ((min_le_right _ _).trans (hu' a))⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Count
end

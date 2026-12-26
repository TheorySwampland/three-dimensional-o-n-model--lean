module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Buffer.Tail
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Buffer.Fourth
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Buffer.Power
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Buffer.Negative

/-! A common envelope for all real powers above minus two. In particular
the inverse square root costs a constant independent of the observation
time, as does any fixed positive power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Buffer

open MeasureTheory Window

variable {m : ℕ} {β Δ p : ℝ}

def moment (β p : ℝ) := max (negative β p)
  (max (positive (centerRate β) p) (positive (leafRate β) p))

theorem moment_pos (hβ : 0 < β) (p : ℝ) : 0 < moment β p :=
  (negative_pos hβ p).trans_le (le_max_left _ _)

theorem center_moment (m : ℕ) (Δ : ℝ) (hβ : 0 < β) (hp : -2 < p) (l : Bool) :
    Integrable (fun x => ‖x.1 l‖ ^ p) (law β m Δ) ∧
    (∫ x, ‖x.1 l‖ ^ p ∂law β m Δ) ≤ moment β p := by
  have hg := center_preserving β m Δ l
  rcases le_total p 0 with h | h
  · obtain ⟨hi,he⟩ := transfer hg (negative_moment hβ hp h (fun z _ => center_density hβ z))
    exact ⟨hi,he.trans (le_max_left _ _)⟩
  obtain ⟨hi,he⟩ := power_of_square (centerRate_pos hβ) h hg.measurable (center_square m Δ hβ l)
  exact ⟨hi,he.trans ((le_max_left _ _).trans (le_max_right _ _))⟩

theorem leaf_moment (hβ : 0 < β) (hΔ : 0 < Δ) (hm : (m:ℝ)*Δ ≤ threshold β)
    (hp : -2 < p) (i : Arm) (j : Fin m) :
    Integrable (fun x => ‖x.2 i j‖ ^ p) (law β m Δ) ∧
    (∫ x, ‖x.2 i j‖ ^ p ∂law β m Δ) ≤ moment β p := by
  have hg := leaf_preserving β hΔ i j
  rcases le_total p 0 with h | h
  · have hv := time_pos hΔ j
    obtain ⟨hi,he⟩ := transfer hg (negative_moment hv hp h (fun _ => leaf_density hβ hv))
    exact ⟨hi,he.trans (le_max_left _ _)⟩
  obtain ⟨hi,he⟩ := power_of_square (leafRate_pos hβ) h hg.measurable (leaf_square hβ hΔ hm i j)
  exact ⟨hi,he.trans ((le_max_right _ _).trans (le_max_right _ _))⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Buffer
end

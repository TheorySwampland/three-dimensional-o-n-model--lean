module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Zero
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Left
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.UniqueSpin

/-! The planar free susceptibility threshold, including zero in the
defining range as in infrared/scale.md, lines 5–18. Monotonicity follows
from the dipole moment comparison in os/vector/endpoint.md, line 172. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

def freeDivergence : Set ℝ :=
  {β : ℝ | 0 ≤ β ∧ ¬ Summable (spinTwoPoint (XY.freeState β))}

def betaChi : ℝ := sInf freeDivergence

theorem freeDivergence_iff {β : ℝ} :
    β ∈ freeDivergence ↔ 0 < β ∧ ¬ Summable (spinTwoPoint (XY.freeState β)) := by
  constructor
  · rintro ⟨hb, hs⟩
    refine ⟨lt_of_le_of_ne hb ?_, hs⟩
    rintro rfl
    exact hs (summable_zero (XY.freeState_gibbs 0))
  · exact fun h => ⟨h.1.le, h.2⟩

open XY.Current in
/-- The free two-point function increases with the inverse temperature. -/
theorem free_twoPoint_mono {β γ : ℝ} (h : 0 ≤ β) (hle : β ≤ γ) (z : Site) :
    spinTwoPoint (XY.freeState β) z ≤ spinTwoPoint (XY.freeState γ) z := by
  let i : ↥({0,z} : Finset Site) := ⟨0, by simp⟩
  let j : ↥({0,z} : Finset Site) := ⟨z, by simp⟩
  have hm := XY.free_moment_mono h hle (integerCharge (dipole i j))
  rw [moment_dipole_real, moment_dipole_real] at hm
  exact hm

open XY.Current in
theorem upward_free {β γ : ℝ} (h : β ∈ freeDivergence) (hle : β ≤ γ) :
    γ ∈ freeDivergence :=
  ⟨h.1.trans hle, fun hs => h.2 (Summable.of_nonneg_of_le
    (spinState_twoPoint_nonneg .blue h.1) (free_twoPoint_mono h.1 hle) hs)⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
end
end

module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Prepare.Definition

/-! All estimates share a single coefficient depending only on the degree
bound. No constant depends on the number of vertices or observation scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Prepare

def score (D : ℝ) := Classical.choose (Charge.charge D power power_gt power_lt)
def ordinary (D : ℝ) := Classical.choose (Charge.ordinary D power power_gt power_lt)
def count (D : ℝ) := Classical.choose (Charge.exception D power power_gt power_lt)
def angle (D : ℝ) := Classical.choose (Chain.angular D)
def boundary (D : ℝ) := Classical.choose (Budget.edge D)

theorem score_pos (D : ℝ) : 0 < score D :=
  (Classical.choose_spec (Charge.charge D power power_gt power_lt)).1

theorem ordinary_pos (D : ℝ) : 0 < ordinary D :=
  (Classical.choose_spec (Charge.ordinary D power power_gt power_lt)).1

theorem count_pos (D : ℝ) : 0 < count D :=
  (Classical.choose_spec (Charge.exception D power power_gt power_lt)).1

theorem angle_pos (D : ℝ) : 0 < angle D := (Classical.choose_spec (Chain.angular D)).1

theorem boundary_pos (D : ℝ) : 0 < boundary D := (Classical.choose_spec (Budget.edge D)).1

def coefficient (D : ℝ) :=
  max 1 (max (3 * score D)
    (max (6 * score D + 4 * (2 * Coordinate.bound) ^ 2)
      (max (8 + count D * (3 * score D + 1))
        (max (angle D * (2 + ordinary D)) (boundary D)))))

theorem coefficient_one (D : ℝ) : 1 ≤ coefficient D := le_max_left _ _

theorem coefficient_pos (D : ℝ) : 0 < coefficient D := one_pos.trans_le (coefficient_one _)

theorem coefficient_energy (D : ℝ) : 3 * score D ≤ coefficient D := by
  simp [coefficient, le_max_iff]

theorem coefficient_thermal (D : ℝ) :
    6 * score D + 4 * (2 * Coordinate.bound) ^ 2 ≤ coefficient D := by
  simp [coefficient, le_max_iff]

theorem coefficient_count (D : ℝ) :
    8 + count D * (3 * score D + 1) ≤ coefficient D := by
  simp [coefficient, le_max_iff]

theorem coefficient_angle (D : ℝ) : angle D * (2 + ordinary D) ≤ coefficient D := by
  simp [coefficient, le_max_iff]

theorem coefficient_boundary (D : ℝ) : boundary D ≤ coefficient D := by
  simp [coefficient, le_max_iff]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Prepare
end

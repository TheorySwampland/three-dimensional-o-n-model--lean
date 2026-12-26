module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Omit
import Mathlib.Tactic

/-! The constant spatial and temporal mode accounts for the entire singularity of the longitudinal sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Real Filter Set
open scoped Topology

variable {s u v t : ℝ} {r : ℕ}

def regularPart (r : ℕ) (t : ℝ) :=
  (∑' j, omitted r t j) + ∑' k : Mode, row r (square k t)

theorem curvature_eq (hr : 0 < r) (ht : 0 < t) :
    curvature r t = 1 / t^2 + regularPart r t := by
  rw [curvature, row_split (Nat.cast_pos.mpr hr) ht, regularPart, add_assoc]

theorem regularPart_nonneg (r : ℕ) (t : ℝ) : 0 ≤ regularPart r t :=
  add_nonneg (tsum_nonneg (omitted_nonneg _ _)) (tsum_nonneg fun _ => row_nonneg _ _)

theorem regularPart_le (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → regularPart r t ≤ C := by
  let f (k : Mode) := 3 * r * (1 / (Energy.length k)^3)
  let C := (∑' j, timeMajorant r j) + ∑' k, f k
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), fun t ht => ?_⟩
  have hu := time_summable (Nat.cast_pos.mpr hr)
  have ho := omitted_le (Nat.cast_pos.mpr hr) ht
  exact le_trans (add_le_add
    ((hu.of_nonneg_of_le (omitted_nonneg _ _) ho).tsum_le_tsum ho hu)
    ((summable_curvature hr ht.le).tsum_le_tsum (row_bound hr ht.le)
      (summable_cube.mul_left (3*(r:ℝ))))) (le_max_right _ C)

theorem curvature_le (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → curvature r t ≤ 1/t^2 + C := by
  obtain ⟨C,hC,h⟩ := regularPart_le hr
  refine ⟨C,hC,fun t ht => ?_⟩
  rw [curvature_eq hr ht]
  exact add_le_add_right (h t ht) _

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end

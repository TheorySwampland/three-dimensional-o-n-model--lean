module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Matsubara
public import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic

/-! The sum of squared pole amplitudes is locally dominated by a summable resolvent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Real Filter Set
open scoped Topology

variable {s u v t : ℝ} {r : ℕ}

def row (s u : ℝ) := ∑' j : ℤ, pole s u j ^ 2

def linear (u : ℝ) := 1 / (4 * (√u)^3)

theorem pole_pos (s : ℝ) (hu : 0 < u) (j : ℤ) : 0 < pole s u j := by
  unfold pole
  positivity

theorem pole_anti (s : ℝ) (hu : 0 < u) (huv : u ≤ v) (j : ℤ) :
    pole s v j ≤ pole s u j :=
  one_div_le_one_div_of_le (by positivity) (add_le_add_right huv _)

theorem pole_le (s : ℝ) (hu : 0 < u) (j : ℤ) : pole s u j ≤ 1 / u :=
  one_div_le_one_div_of_le hu (le_add_of_nonneg_left (sq_nonneg _))

theorem pole_sq_le (s : ℝ) (hu : 0 < u) (huv : u ≤ v) (j : ℤ) :
    pole s v j ^ 2 ≤ pole s u j * (1 / u) := by
  have h := pole_anti s hu huv j
  rw [sq]
  exact mul_le_mul h (h.trans (pole_le s hu j)) (pole_pos s (hu.trans_le huv) _).le
    (pole_pos s hu _).le

theorem summable_row (hs : 0 < s) (hu : 0 < u) :
    Summable (fun j : ℤ => pole s u j ^ 2) :=
  ((matsubara_real hs hu).summable.mul_right (1/u)).of_nonneg_of_le (fun _ => sq_nonneg _)
    (pole_sq_le s hu le_rfl)

theorem row_nonneg (s u : ℝ) : 0 ≤ row s u := tsum_nonneg fun _ => sq_nonneg _

theorem row_le (hs : 0 < s) (hu : 0 < u) :
    row s u ≤ (s / (2 * √u) + response s u) * (1 / u) :=
  hasSum_le (pole_sq_le s hu le_rfl) (summable_row hs hu).hasSum
    ((matsubara_real hs hu).mul_right (1/u))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end

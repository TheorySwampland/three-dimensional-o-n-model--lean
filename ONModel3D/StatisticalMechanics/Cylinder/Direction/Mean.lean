module

public import ONModel3D.StatisticalMechanics.Cylinder.Vacuum.Rotation

/-! Equivariance and unit bound for the average spin of a transverse slice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Direction

open MeasureTheory Vacuum
open scoped InnerProductSpace ENNReal

variable {N L : ℕ+} {t ε : ℝ}

def layerMean (s : Layer N L) : SpinSpace N :=
  ((L.val : ℝ)^2)⁻¹ • ∑ x, (s x).val

theorem continuous_mean : Continuous (layerMean (N := N) (L := L)) := by
  unfold layerMean
  fun_prop

theorem mean_turn (g : GroupO N) (s : Layer N L) :
    layerMean (turn L g s) = orthogonal g (layerMean s) := by
  simp only [layerMean, turn_apply, map_smul, map_sum]

theorem mean_norm (s : Layer N L) : ‖layerMean s‖ ≤ 1 := by
  have hL : (0 : ℝ) < L.val := by exact_mod_cast L.pos
  rw [layerMean, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans_eq ?_
  simp [norm_eq_of_mem_sphere, Square, ZMod.card]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Direction
end

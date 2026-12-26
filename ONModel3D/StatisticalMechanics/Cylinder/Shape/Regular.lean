module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Bound
public import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! The regular part is bounded at the lower endpoint and tends to zero at large scaled field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Real Filter Set
open scoped Topology

variable {s u v t : ℝ} {r : ℕ}

theorem row_limit (hr : 0 < r) : Tendsto (row r) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := 3 * (r:ℝ))).div_atTop
    ((tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp Real.tendsto_sqrt_atTop)
  refine squeeze_zero' (.of_forall fun _ => row_nonneg _ _) ?_ h
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  exact row_decay (by exact_mod_cast hr) (Real.one_le_sqrt.mpr hx)

theorem spatial_limit (hr : 0 < r) :
    Tendsto (fun t => ∑' k : Mode, row r (square k t)) atTop (𝓝 0) := by
  have h : Tendsto (fun t => ∑' k : Mode, row r (square k t)) atTop (𝓝 (∑' _ : Mode, (0:ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (f := fun t k => row r (square k t))
      (summable_cube.mul_left (3*(r:ℝ))) ?_ ?_
    · intro k
      exact (row_limit hr).comp (tendsto_atTop_add_const_left atTop (omega k ^ 2) tendsto_id)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht k
    rw [Real.norm_of_nonneg (row_nonneg _ _)]
    exact row_bound hr ht k
  simpa only [tsum_zero] using h

theorem regularPart_limit (hr : 0 < r) : Tendsto (regularPart r) atTop (𝓝 0) := by
  have h := (row_limit hr).add (spatial_limit hr)
  rw [add_zero] at h
  refine squeeze_zero' (.of_forall (regularPart_nonneg _)) ?_ h
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [regularPart, row_split (Nat.cast_pos.mpr hr) ht]
  exact add_le_add_left (le_add_of_nonneg_left (by positivity)) _

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end

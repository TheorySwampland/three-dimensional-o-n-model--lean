module

public import ONModel3D.StatisticalMechanics.Cylinder.Chart.Coordinate
public import ONModel3D.StatisticalMechanics.Cylinder.Direction.Pole
import Mathlib.Tactic

/-! Central projection from the upper hemisphere onto the tangent plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Chart

open MeasureTheory Set Filter Rotor
open scoped Pointwise ENNReal Topology

variable {N L : ℕ+}

open Direction

def upper (N : ℕ+) : Set (Spin N) := {s | 0 < s.val 0}

def ratio (s : Spin N) : Field N := fun j => s.val j / s.val 0

def height (y : Field N) : ℝ := ‖pack (y, 1)‖⁻¹

theorem norm_pack_pos (y : Field N) : 0 < ‖pack (y, 1)‖ := by
  apply norm_pos_iff.mpr
  intro h
  have he := pack_zero y 1
  simp [h] at he

theorem height_pos (y : Field N) : 0 < height y := inv_pos.mpr (norm_pack_pos y)

theorem continuous_height (N : ℕ+) : Continuous (height (N := N)) :=
  ((continuous_pack N).comp (continuous_id.prodMk continuous_const)).norm.inv₀
    fun y => (norm_pack_pos y).ne'

def ray (y : Field N) : Spin N :=
  ⟨height y • pack (y, 1), by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (height_pos y).le,
      height, inv_mul_cancel₀ (norm_pack_pos y).ne']⟩

theorem continuous_ray (N : ℕ+) : Continuous (ray (N := N)) :=
  ((continuous_height N).smul
    ((continuous_pack N).comp (continuous_id.prodMk continuous_const))).subtype_mk _

theorem ray_zero (y : Field N) : (ray y).val 0 = height y := by
  change height y * pack (y, 1) 0 = _
  rw [pack_zero, mul_one]

theorem ratio_ray (y : Field N) : ratio (ray y) = y := by
  funext j
  rw [ratio, ray_zero]
  change height y * pack (y, 1) j / height y = _
  rw [pack_axis, mul_div_cancel_left₀ _ (height_pos y).ne']

theorem ray_ratio {s : Spin N} (hs : s ∈ upper N) : ray (ratio s) = s := by
  change 0 < s.val 0 at hs
  have hp : pack (ratio s, 1) = (s.val 0)⁻¹ • s.val := by
    apply PiLp.ext
    intro i
    change pack (ratio s, 1) i = (s.val 0)⁻¹ * s.val i
    rcases (Fin.zero_le i).eq_or_lt with h | h
    · subst i
      rw [pack_zero, inv_mul_cancel₀ hs.ne']
    rw [pack_axis _ _ ⟨i, h⟩, ratio, div_eq_mul_inv, mul_comm]
  apply Subtype.ext
  change ‖pack (ratio s, 1)‖⁻¹ • pack (ratio s, 1) = s.val
  rw [hp, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hs).le, norm_eq_of_mem_sphere s, mul_one,
    inv_inv, smul_inv_smul₀ hs.ne']

theorem ratio_north (N : ℕ+) : ratio (north N) = 0 := by
  funext j
  simp [ratio, north_apply, j.property.ne']

theorem height_zero (N : ℕ+) : height (0 : Field N) = 1 := by
  have h : north N ∈ upper N := by simp [upper, north_apply]
  rw [← ratio_north, ← ray_zero, ray_ratio h, north_apply, ite_eq_left rfl]

theorem continuousAt_ratio {s : Spin N} (hs : s ∈ upper N) : ContinuousAt ratio s := by
  refine continuousAt_pi.mpr fun i => ContinuousAt.div ?_ ?_ (ne_of_gt hs)
  · exact ((PiLp.continuous_apply 2 _ i.val).comp continuous_subtypeVal).continuousAt
  exact ((PiLp.continuous_apply 2 _ (0:Fin N)).comp continuous_subtypeVal).continuousAt

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Chart
end

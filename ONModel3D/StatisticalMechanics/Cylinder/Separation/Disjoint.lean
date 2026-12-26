module

public import ONModel3D.StatisticalMechanics.Cylinder.Separation.Definition
import Mathlib.Tactic

/-! Rotation of the second layer moves its direction relative to
the pole by the distance to the new first column. The stabilizer
and the translation have no effect on this distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Separation

open MeasureTheory Filter Direction
open Cylinder.Frame
open Restriction (H)
open Vacuum (turn orthogonal)
open scoped InnerProductSpace ComplexConjugate

variable {N L d : ℕ+} {β m A b t : ℝ} {r : ℕ}

theorem distance_le (x y : Spin N) : dist x y ≤ 2 := by
  rw [Subtype.dist_eq, dist_eq_norm]
  exact (norm_sub_le _ _).trans (by rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere]; norm_num)

theorem act_dist (g : GroupO N) (x y : Spin N) :
    dist (act g x) (act g y) = dist x y := (orthogonal g).isometry.dist_eq _ _

theorem combined_dist (g : GroupO N) (h : H N) (y : Square L)
    {s : Layer N L} (hs : layerMean s ≠ 0) :
    dist (normal (Copy.combined (g*h.val) y s)) (north N) =
      dist (normal s) (column g) := by
  rw [Copy.combined_apply, normal_translate, normal_turn _ hs, ← act_dist (g*h.val),
    ← act_mul, mul_inv_cancel, act_one, act_mul, act_stabilizer, act_north]

theorem disjoint (hm : 0 < m) (g : GroupO N) (y : Square L) (h : H N)
    (z : Layer N L × Layer N L) (hz : z ∈ cap N L m (dist (column g) (north N))) :
    (z.1,Copy.combined (g*h.val) y z.2) ∉ cap N L m (dist (column g) (north N)) := by
  intro hu
  have hs : layerMean z.2 ≠ 0 := norm_pos_iff.mp ((half_pos hm).trans_le hz.1)
  have he : dist (normal z.2) (column g) < dist (column g) (north N) / 3 := by
    rw [← combined_dist g h y hs]
    exact hu.2
  have hf := hz.2
  rw [dist_comm (normal z.2)] at he
  linarith only [he,hf,dist_triangle (column g) (normal z.2) (north N), dist_nonneg (x := column g)
    (y := north N)]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Separation
end

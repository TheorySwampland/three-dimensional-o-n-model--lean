module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Band.Geometry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Orient local coordinates toward the positive hemisphere, including
on facets that intersect both halves. A child and its parent always
use the same orientation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Atlas
open QFTInfra.Foundation (Point)

namespace Orientation

variable {n b m : ℕ} {μ c : ℝ}


theorem sign (x : Fin (2*n)) : 0 < tick x ↔ n ≤ x.val := by
  have hn : 0 < n := by have := x.isLt; omega
  rw [tick,sub_pos,lt_div_iff₀ (by positivity : 0 < (n:ℝ)),one_mul]
  constructor
  · intro h
    by_contra! he
    have ht : (x.val:ℝ)+1 ≤ n := by exact_mod_cast he
    linarith
  intro h
  linarith [show (n:ℝ) ≤ x.val from Nat.cast_le.mpr h]

theorem subdivide_sign (x : Fin (2*n)) (i : Fin b) :
    0 < tick (subdivide n b (x,i)) ↔ 0 < tick x := by
  rw [sign,sign,subdivide_val,Nat.mul_comm n]
  constructor
  · intro h
    by_contra! he
    have ht := Nat.mul_le_mul_left b he
    rw [Nat.mul_succ] at ht
    omega
  exact fun h => le_trans (Nat.mul_le_mul_left b h) (Nat.le_add_left _ _)

theorem positive (y : Cell n) (i : Fin 4) : 0 < y.center i ↔ 0 < y.pivot i := by
  change 0 < ‖y.pivot‖⁻¹ * y.pivot i ↔ _
  rw [mul_pos_iff_of_pos_left (inv_pos.mpr y.pivot_pos)]

theorem same (y : Cell n) (j : Cell.Digit b) :
    (y.child j).center ∈ half ↔ y.center ∈ half := by
  change 0 < (y.child j).center 0 ↔ 0 < y.center 0
  rw [positive,positive]
  rcases Fin.eq_self_or_eq_succAbove y.1 0 with h | ⟨i,h⟩
  · rw [h]
    change 0 < (y.child j).pivot (y.child j).1 ↔ _
    rw [Cell.fixed,Cell.fixed]
    rfl
  rw [h]
  change 0 < (y.child j).pivot ((y.child j).1.succAbove i) ↔ _
  rw [Cell.free,Cell.free]
  exact subdivide_sign _ _

def choose (y : Cell n) := if y.center ∈ half then y else y.mirror

theorem choose_mirror (y : Cell n) : choose y.mirror = choose y := by
  simp only [choose,Cell.center_mirror,Cell.mirror_mirror]
  have he : flip y.center ∈ half ↔ y.center ∉ half := by
    rw [← Cell.center_mirror,y.mirror_side]
  by_cases h : y.center ∈ half <;> simp [he,h]

end Orientation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end

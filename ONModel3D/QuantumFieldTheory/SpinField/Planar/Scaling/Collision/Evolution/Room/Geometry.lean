module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Definition

/-! The time coordinate controls the distance from either endpoint
and the gap to the corresponding reflecting plane. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution

open QFTInfra.Foundation
open Vertical (center barrier)
open Pole (tip_apply)

variable {x y : Point 2} {r c : ℝ}

theorem abs_time_sub_le_dist (x y : Point 2) : |x 0 - y 0| ≤ dist x y := by
  simpa only [dist_eq_norm, Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (x - y) 0

theorem le_dist_center (e : Bool) (hx : r ≤ x 0 ∧ x 0 ≤ 1-r) : r ≤ dist (center e) x := by
  have hd := abs_le.mp (abs_time_sub_le_dist (center e) x)
  cases e <;> simp only [center, Bool.false_eq_true, ↓reduceIte, Pi.zero_apply, tip_apply] at hd ⊢
    <;> linarith only [hd.1, hd.2, hx.1, hx.2]

theorem le_dist_of_near {e : Bool} (hx : dist x (center e) ≤ c)
    (hy : r ≤ y 0 ∧ y 0 ≤ 1-r) : r-c ≤ dist x y := by
  rw [dist_comm] at hx
  linarith only [hx, le_dist_center e hy, dist_triangle (center e) x y]

theorem Band.dist_center (A : Band) (e : Bool) (hx : x ∈ A.set) : A.ρ ≤ dist (center e) x :=
  le_dist_center e (A.time x hx)

theorem barrier_axis (e : Bool) (c : ℝ) : (barrier e c).axis = 0 := by
  cases e <;> rfl

theorem barrier_gap (e : Bool) (c : ℝ) (hx : r ≤ x 0 ∧ x 0 ≤ 1-r) :
    r-c ≤ (barrier e c).gap x := by
  cases e
  · exact sub_le_sub hx.1 (le_refl c)
  · change r-c ≤ 1-c-x 0
    linarith only [hx.2]

theorem opposite_gap (e : Bool) (c : ℝ) : (barrier e c).gap (center (!e)) = 1-c := by
  cases e <;> simp [Ring.Wall.gap, barrier, Lower.wall, center, tip_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution

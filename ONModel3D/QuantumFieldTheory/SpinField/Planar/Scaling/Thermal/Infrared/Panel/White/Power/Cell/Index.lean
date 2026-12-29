module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Cell.Containment

/-! Distances in the public small-cell coordinates agree exactly
with distances between their physical lattice centers after scaling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid

open StatisticalMechanics
open Equator.Window.Ramp.Budget.Plan.Scale
open Equator.Window.Ramp.Budget.Geometry

theorem corner_distance {r : ℕ} (hr : 0 < r) (x y : Site) :
    dist (corner r x) (corner r y) = (r:ℝ) * dist x y := by
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hcoord (j) : dist (corner r x j) (corner r y j) = dist (x j) (y j) * (r:ℝ) := by
    simp only [Int.dist_eq, corner, ← sub_mul, abs_mul, Int.cast_mul,
      Int.cast_natCast, abs_of_nonneg hr'.le]
  apply le_antisymm
  · rw [dist_pi_le_iff (mul_nonneg hr'.le dist_nonneg)]
    intro j
    rw [hcoord, mul_comm]
    exact mul_le_mul_of_nonneg_left (dist_le_pi_dist _ _ _) hr'.le
  · rw [mul_comm, ← le_div_iff₀ hr', dist_pi_le_iff (div_nonneg dist_nonneg hr'.le)]
    intro j
    rw [le_div_iff₀ hr', ← hcoord]
    exact dist_le_pi_dist _ _ _

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N) {U : Finset Site}

theorem location_distance (ω : t.Ω U) (a b : ↥(t.B U)) :
    dist (location t.r ω a) (location t.r ω b) =
      (t.r:ℝ) * dist (ω.2 a).val (ω.2 b).val :=
  corner_distance t.size.positive _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid
end

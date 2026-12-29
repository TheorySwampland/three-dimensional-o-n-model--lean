module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Cell.Index

/-! Count the possible microcells globally and within one active parent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid

open Finset StatisticalMechanics
open Equator.Window.Ramp.Budget.Geometry Equator.Window.Ramp.Budget.Plan.Scale
open PhaseDiagram.Decay.Radial (rad mem_box_iff)
open scoped BigOperators
variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N)

theorem rad_distance (p q : Site) : (rad (q-p) : ℝ) = dist q p := by
  have hr (z : Site) : rad z = NonGaussian.Charge.Tail.radius z :=
    le_antisymm (mem_box_iff.mp (NonGaussian.Charge.Tail.radius_le.mp le_rfl))
      (NonGaussian.Charge.Tail.radius_le.mpr (mem_box_iff.mpr le_rfl))
  rw [hr, ← Equator.Window.Prediction.gap, Equator.Window.Prediction.gap_cast]

theorem selected_position {U : Finset Site} {ω : t.Ω U} {a : ↥(t.B U)}
    (ha : a ∈ t.selected ω) : (ω.2 a).val ∈ U.image (cell t.r) :=
  image_mono _ allowed_subset (mem_filter.mp ha).2

def debitPositions (U : Finset Site) (i : ℕ) (x : Site) : Finset Site :=
  (U.image (cell t.r)).filter (fun y => y ≠ x ∧ corner t.r y ∈ t.parent (corner t.r x) i)

theorem debitPositions_dist {U : Finset Site} {i : ℕ} {x p q : Site}
    (hp : p ∈ t.debitPositions U i x) (hq : q ∈ t.debitPositions U i x) :
    (rad (q-p) : ℝ) ≤ N^(t.height (i+1)) := by
  have hp' := (mem_filter.mp hp).2.2
  have hq' := (mem_filter.mp hq).2.2
  have hq'' : corner t.r q ∈ t.parent (corner t.r p) i := by
    rw [t.parent_eq i hp']
    exact hq'
  have hr : 0 < (t.r : ℝ) := Nat.cast_pos.mpr t.size.positive
  apply le_of_mul_le_mul_left _ hr
  rw [rad_distance, ← corner_distance t.size.positive]
  exact (t.parent_distance _ hq'').trans ((Nat.cast_le.mpr (t.mesh_le_radius i)).trans
    (radius_bound t.resolution.inner t.size.one (t.height_nonneg (i+1))).2)

theorem outer_positions {U : Finset Site} {c : Site} (hU : U ⊆ move c (box (2*R))) :
    ((U.image (cell t.r)).card : ℝ) ≤ 1728 * N^3 := by
  have hr : 0 < (t.r : ℝ) := Nat.cast_pos.mpr t.size.positive
  have hdist (p : Site) (hp : p ∈ U.image (cell t.r)) :
      (rad (cell t.r c-p) : ℝ) ≤ 4*N := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
    have h₁ := cell_dist t.size.positive (cell_corner t.size.positive (cell t.r c))
    have h₂ := cell_dist t.size.positive (cell_corner t.size.positive (cell t.r y)).symm
    have h₃ := Equator.Window.Bridge.in_cube.mp (hU hy)
    have h₄ := t.size.exact_radius
    have hu : dist (corner t.r (cell t.r c)) (corner t.r (cell t.r y)) ≤ (t.r:ℝ)*(4*N) := by
      refine (dist_triangle _ c _).trans ((add_le_add h₁
        ((dist_triangle _ y _).trans (add_le_add (by simpa only [dist_comm c] using h₃) h₂))).trans ?_)
      push_cast
      rw [h₄]
      have ht := mul_le_mul_of_nonneg_right t.size.one hr.le
      nlinarith only [ht]
    rw [corner_distance t.size.positive, ← rad_distance] at hu
    exact le_of_mul_le_mul_left hu hr
  simpa only [show (27:ℝ)*4^3 = 1728 by norm_num] using
    Price.position_card (U.image (cell t.r)) (cell t.r c) t.size.one (by norm_num) hdist

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid
end

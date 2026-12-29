module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Cell.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Spin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The dyadic cells contain the actual trial boxes and their adjacent
walls. The deterministic middle annulus contains every sampled parent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid

open Finset StatisticalMechanics
open Equator.Window Equator.Window.Ramp Equator.Window.Ramp.Budget
open Equator.Window.Ramp.Budget.Plan.Scale
open Equator.Window.Ramp.Budget.Geometry

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N) {i : ℕ}

theorem mesh_le_radius (i : ℕ) : t.mesh i ≤ radius t.r N (t.height (i+1)) := by
  apply Nat.le_floor
  rw [t.height_succ]
  exact (period_bounds t.r t.size.one (add_nonneg (t.height_nonneg i) t.resolution.width.le)).2

theorem mesh_le_padding (hi : i < t.f) : t.mesh i ≤ t.w := by
  have hl := t.layer_bound _ (t.layer_mem hi)
  apply Nat.cast_le (α := ℝ) |>.mp
  refine (period_bounds t.r t.size.one (t.resolution.reserve.le.trans hl.1)).2.trans ?_
  simpa only [one_mul] using! t.size.fits
    ((by norm_num : (1:ℝ) ≤ 8).trans t.large) hl.2

theorem parent_distance (o : Site) {y : Site} (hy : y ∈ t.parent o i) :
    dist y o ≤ t.mesh i :=
  cell_dist (t.mesh_pos i) ((t.parent_mem o y i).mp hy)

theorem child_subset (o : Site) (i : ℕ) :
    t.child o i ⊆ move o (box (radius t.r N (t.height i))) := by
  cases i with
  | zero => rw [t.height_zero, radius_zero]; exact Subset.rfl
  | succ i =>
    exact fun _ hy => Bridge.in_cube.mpr
      ((t.parent_distance o hy).trans (Nat.cast_le.mpr (t.mesh_le_radius i)))

theorem outer_pos (i : ℕ) : 1 ≤ t.outerRadius i := by
  apply radius_pos t.resolution.inner t.size.one
  linarith only [t.height_nonneg i, t.resolution.narrow, t.resolution.reserve]

theorem trial_le_outer (i : ℕ) : 2 * t.length i ≤ t.outerRadius i := by
  have he : t.height i + sigma t.α (step t.J) + sigma t.α (step t.J) ≤
      t.height i + step t.J - sigma t.α (step t.J) := by
    linarith only [t.resolution.narrow, t.resolution.reserve]
  have hN := Real.rpow_le_rpow_of_exponent_le t.size.one he
  rw [Real.rpow_add t.size.base] at hN
  have hp := Real.rpow_nonneg t.size.base.le (t.height i + sigma t.α (step t.J))
  have hs := mul_le_mul_of_nonneg_left t.resolution.two hp
  apply Nat.le_floor
  rw [Nat.cast_mul, Nat.cast_ofNat]
  have hl : (t.length i : ℝ) ≤ t.r * N^(t.height i + sigma t.α (step t.J)) :=
    (radius_bound t.resolution.inner t.size.one
      (add_nonneg (t.height_nonneg i) t.resolution.reserve.le)).2
  calc
    _ ≤ 2 * ((t.r:ℝ) * N^(t.height i + sigma t.α (step t.J))) :=
      mul_le_mul_of_nonneg_left hl (by norm_num)
    _ = (t.r:ℝ) * (N^(t.height i + sigma t.α (step t.J)) * 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hs.trans hN) (Nat.cast_nonneg _)

variable {U : Finset Site}

theorem parent_of_dist (hi : i < t.f) (ω : t.Ω U) {b : ↥(t.B U)}
    (hb : b ∈ t.selected ω) {y : Site}
    (hy : dist y (location t.r ω b) ≤ 2 * ((t.r:ℝ) * N^(t.height (i+1)-t.σ))) :
    y ∈ t.parent (location t.r ω b) i := by
  have hl := t.layer_mem hi
  rw [t.height_succ] at hy
  exact (t.parent_mem _ _ i).mpr
    (kept_clear t.size.positive t.size.one (t.layer_bound _ hl).1 hl ω hb hy)

theorem outer_covers (hi : i < t.f) (ω : t.Ω U) {b : ↥(t.B U)}
    (hb : b ∈ t.selected ω) :
    move (location t.r ω b) (box (2 * t.outerRadius i)) ⊆ t.parent (location t.r ω b) i := by
  intro y hy
  apply t.parent_of_dist hi ω hb
  rw [t.height_succ]
  have hy' := Bridge.in_cube.mp hy
  rw [Nat.cast_mul, Nat.cast_two] at hy'
  exact hy'.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by
    have := t.size.base
    positivity)) zero_le_two)

theorem outer_neighborhood (hi : i < t.f) (ω : t.Ω U) {b : ↥(t.B U)}
    (hb : b ∈ t.selected ω) :
    neighborhood (move (location t.r ω b) (box (t.outerRadius i))) ⊆
      t.parent (location t.r ω b) i := by
  refine (Prediction.surround _ _).trans fun y hy => t.outer_covers hi ω hb ?_
  exact Bridge.in_cube.mpr ((Bridge.in_cube.mp hy).trans
    (Nat.cast_le.mpr (by have := t.outer_pos i; omega)))

theorem trial_neighborhood (hi : i < t.f) (ω : t.Ω U) {b : ↥(t.B U)}
    (hb : b ∈ t.selected ω) :
    neighborhood (move (location t.r ω b) (box (2 * t.length i))) ⊆
      t.parent (location t.r ω b) i := by
  refine (Prediction.surround _ _).trans fun y hy => t.outer_covers hi ω hb ?_
  exact Bridge.in_cube.mpr ((Bridge.in_cube.mp hy).trans
    (Nat.cast_le.mpr (by have := t.trial_le_outer i; have := t.outer_pos i; omega)))

theorem child_subset_outer (o : Site) (i : ℕ) :
    t.child o i ⊆ move o (box (t.outerRadius i)) := by
  intro y hy
  refine Bridge.in_cube.mpr ((Bridge.in_cube.mp (t.child_subset o i hy)).trans
    (Nat.cast_le.mpr (radius_mono _ t.size.one ?_)))
  linarith only [t.resolution.narrow, t.resolution.reserve]

variable {c : Site} {D J : Finset Site} (g : Gap c R D)

theorem parent_region (hw : 1 / g.width ≤ N^t.β) (hi : i < t.f)
    (ω : t.Ω (t.U g J)) (b : ↥(t.B (t.U g J))) :
    t.parent (location t.r ω b) i ⊆ t.W g J := by
  intro y hy
  exact Geometry.support t.size.positive t.size.side_pos (t.size.width g.width_pos hw)
    t.size.block_fits ω b (Bridge.in_cube.mpr
      ((t.parent_distance _ hy).trans (Nat.cast_le.mpr (t.mesh_le_padding hi))))

theorem parent_middle (hw : 1 / g.width ≤ N^t.β) (hi : i < t.f)
    (ω : t.Ω (t.U g J)) (b : ↥(t.B (t.U g J))) :
    t.parent (location t.r ω b) i ⊆ g.middle :=
  (t.parent_region g hw hi ω b).trans Geometry.region_middle

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid
end

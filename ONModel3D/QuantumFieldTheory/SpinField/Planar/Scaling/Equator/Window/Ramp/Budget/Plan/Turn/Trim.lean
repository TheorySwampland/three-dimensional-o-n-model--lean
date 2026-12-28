module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Room
import Mathlib.Tactic.Linarith

/-! The intermediate true wall encloses the current channel and lies
strictly inside its parent. Enlarging the child by a fixed fraction of
the clearance leaves space to restore omitted Gaussian reports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open Finset StatisticalMechanics Scale Budget.Geometry
open NonGaussian.Encounter (cube)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N)
    {U : Finset Site} {i : ℕ} {o : Site}

def child (o : Site) : ℕ → Finset Site
  | 0 => move o (box t.r)
  | i+1 => t.parent o i

def inset (o : Site) (i : ℕ) :=
  inner (t.mesh i) 1 (cell (t.mesh i) o)

def chamber (o : Site) (i : ℕ) :=
  halo (t.child o i) (128 * t.reopen i)

def innerWall (o : Site) (i : ℕ) :=
  halo (t.child o i) (128 * t.reopen i+1) \ t.chamber o i

def withdraw (o : Site) (i : ℕ) :=
  halo (t.innerWall o i ∪ t.wall o (i+1)) (16 * t.reopen i)

theorem wall_child (o : Site) (i : ℕ) : t.wall o i ⊆ t.child o i := by
  cases i with
  | zero => exact Subset.rfl
  | succ i => exact sdiff_subset

theorem wall_chamber (o : Site) (i : ℕ) : t.wall o i ⊆ t.chamber o i :=
  (t.wall_child o i).trans (self_halo _ _)

theorem inset_parent (o : Site) (i : ℕ) : t.inset o i ⊆ t.parent o i :=
  inner_subset ..

theorem parent_cube (o : Site) (i : ℕ) :
    t.parent o i ⊆ move o (box (t.extent i)) := by
  have hm : 0 < t.mesh i := period_pos t.size.positive _ _
  intro x hx
  exact Bridge.in_cube.mpr ((cell_dist hm ((cell_iff hm).mpr hx)).trans
    (Nat.cast_le.mpr (t.mesh_extent i)))

theorem child_cube (o : Site) (i : ℕ) :
    t.child o i ⊆ move o (box (radius t.r N (t.height i))) := by
  cases i with
  | zero =>
    rw [show t.height 0 = 0 by simp [height],radius_zero]
    exact Subset.rfl
  | succ i => exact t.parent_cube o i

theorem inner_cube (o : Site) (i : ℕ) :
    t.innerWall o i ⊆ move o (box (2 * radius t.r N (t.height i))) := by
  have ha := t.reopen_small i
  have hb := radius_pos t.resolution.inner t.size.one (Past.height_nonneg t i)
  exact sdiff_subset.trans (halo_cube (t.child_cube o i) (by omega))

theorem expanded_short (i : ℕ) :
    2 * radius t.r N (t.height i) ≤ t.length i := by
  rw [length,trialRadius]
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_two]
  refine le_trans (mul_le_mul
    (by norm_num : (2:ℝ) ≤ 1024)
    (radius_bound t.resolution.inner t.size.one (Past.height_nonneg t i)).2
    (Nat.cast_nonneg _) (by norm_num)) ?_
  exact t.magnify le_rfl


variable {ω : t.Ω U} {b : ↥(t.B U)}

theorem inset_cover (hi : i < t.f) (hb : b ∈ t.selected ω) :
    move (location t.r ω b) (box (t.outerRadius i)) ⊆ t.inset (location t.r ω b) i :=
  inset_cube (t.covers hi ω hb) (by have := (t.radii hi).2.1; omega)

theorem inset_limit (hi : i < t.f) (hb : b ∈ t.selected ω) :
    move (location t.r ω b) (box (2 * radius t.r N (t.height i))) ⊆
      t.inset (location t.r ω b) i := by
  intro x hx
  exact t.inset_cover hi hb (Bridge.in_cube.mpr ((Bridge.in_cube.mp hx).trans
    (Nat.cast_le.mpr ((t.expanded_short i).trans (t.radii hi).2.1.le))))

theorem inner_inset (hi : i < t.f) (hb : b ∈ t.selected ω) :
    t.innerWall (location t.r ω b) i ⊆ t.inset (location t.r ω b) i :=
  (t.inner_cube _ i).trans (t.inset_limit hi hb)

theorem chamber_inset (hi : i < t.f) (hb : b ∈ t.selected ω) :
    t.chamber (location t.r ω b) i ⊆ t.inset (location t.r ω b) i :=
  (halo_cube (t.child_cube _ i) (by have := t.reopen_small i; omega)).trans
    (t.inset_limit hi hb)


theorem trial_inset (hi : i < t.f) (hb : b ∈ t.selected ω) :
    Trial.Relay.offset (location t.r ω b) (t.length i) ⊆ t.inset (location t.r ω b) i := by
  intro x hx
  exact t.inset_cover hi hb (Bridge.in_cube.mpr
    ((Bridge.in_cube.mp (Trial.Relay.offset_subset _ _ hx)).trans
      (Nat.cast_le.mpr (t.radii hi).2.1.le)))

theorem withdraw_cover (hi : i < t.f) (hb : b ∈ t.selected ω) :
    t.withdraw (location t.r ω b) i ⊆ move (location t.r ω b) (box (2 * t.extent i)) := by
  have h := union_subset ((t.inner_inset hi hb).trans (t.inset_parent _ i))
    (t.wall_child (location t.r ω b) (i+1))
  apply halo_cube (h.trans (t.parent_cube _ i))
  have := (t.reopen_outer i).trans (t.outer_extent i)
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
end

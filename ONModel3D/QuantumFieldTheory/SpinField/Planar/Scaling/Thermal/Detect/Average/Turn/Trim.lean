module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Withdraw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Past.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Resolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The intermediate true wall encloses the current channel and lies
strictly inside its parent, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Grid

section

variable {β : ℝ}

open Finset StatisticalMechanics Scale Budget.Geometry
open NonGaussian.Encounter (cube)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid β ν R N)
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
    t.child o i ⊆ move o (box (Scale.radius t.r N (t.height i))) := by
  cases i with
  | zero =>
    rw [show t.height 0 = 0 by simp [height],radius_zero]
    exact Subset.rfl
  | succ i => exact t.parent_cube o i

theorem inner_cube (o : Site) (i : ℕ) :
    t.innerWall o i ⊆ move o (box (2 * Scale.radius t.r N (t.height i))) := by
  have ha := t.reopen_small i
  have hb := radius_pos t.resolution.inner t.size.one (Past.height_nonneg t i)
  exact sdiff_subset.trans (halo_cube (t.child_cube o i) (by omega))

theorem expanded_short (i : ℕ) :
    2 * Scale.radius t.r N (t.height i) ≤ t.length i := by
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
    move (location t.r ω b) (box (2 * Scale.radius t.r N (t.height i))) ⊆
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

end

section

variable {β : ℝ}

open Finset StatisticalMechanics Scale Budget.Geometry

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid β ν R N)
    {U S J : Finset Site} {i : ℕ} {c : Site}

theorem withdraw_card {ω : t.Ω U} {b : ↥(t.B U)}
    (hi : i < t.f) (hb : b ∈ t.selected ω) :
    ((t.withdraw (location t.r ω b) i).card : ℝ) ≤
      125 * ((t.r:ℝ) * N^(t.height i + step t.J))^3 := by
  have hm := card_le_card (t.withdraw_cover hi hb)
  rw [move,card_map,PhaseDiagram.Pressure.box_card] at hm
  have he := radius_pos t.resolution.inner t.size.one (Past.height_nonneg t (i+1))
  change 1 ≤ t.extent i at he
  have hx := pow_le_pow_left₀ (Nat.zero_le _) (show
    2*(2*t.extent i)+1 ≤ 5 * t.extent i by omega) 3
  have hr := radius_bound t.resolution.inner t.size.one (Past.height_nonneg t (i+1))
  rw [← Past.height_succ t]
  refine (Nat.cast_le.mpr (hm.trans hx)).trans ?_
  rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,mul_pow]
  convert mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hr.2 3)
    (by norm_num : (0:ℝ) ≤ 5^3) using 1
  all_goals norm_num [extent]

theorem inset_card (o : Site) (i : ℕ) :
    (t.inset o i).card ≤ (t.extent i)^3 := by
  refine (card_le_card (t.inset_parent o i)).trans ?_
  rw [parent,NonGaussian.Encounter.cube_card]
  exact Nat.pow_le_pow_left (t.mesh_extent i) 3

variable (g : Gap c R S) {ω : t.Ω (t.U g J)} {b : ↥(t.B (t.U g J))}

theorem withdraw_room (hw : 1/g.width ≤ N^t.β) (hi : i < t.f) (hb : b ∈ t.selected ω) :
    halo (t.withdraw (location t.r ω b) i) (t.reopen i + 1) ⊆ t.W g J := by
  have h := radius_pos t.resolution.inner t.size.one (Past.height_nonneg t (i+1))
  change 1 ≤ t.extent i at h
  have hs := (t.reopen_outer i).trans (t.outer_extent i)
  have ht := t.extent_limit hi
  exact (halo_cube (t.withdraw_cover hi hb) (by omega : 2*t.extent i + (t.reopen i + 1) ≤ t.w)).trans
    (Geometry.support t.size.positive t.size.side_pos (t.size.width g.width_pos hw)
      t.size.block_fits ω b)

theorem withdraw_inside (hw : 1/g.width ≤ N^t.β) (hi : i < t.f) (hb : b ∈ t.selected ω) :
    t.withdraw (location t.r ω b) i ⊆ t.W g J :=
  (self_halo _ _).trans (t.withdraw_room g hw hi hb)

theorem reopen_cover (hw : 1/g.width ≤ N^t.β) (hi : i < t.f)
    (hb : b ∈ t.selected ω) {x : Site} (hx : x ∈ t.withdraw (location t.r ω b) i) :
    move x (box (t.reopen i + 1)) ⊆ t.W g J :=
  fun _ hy => t.withdraw_room g hw hi hb (mem_biUnion.mpr ⟨x,hx,hy⟩)

theorem clear_pins (J : Finset Site) : Disjoint J (t.W g J) := by
  have hw : 0 < (t.w:ℝ) := Nat.cast_pos.mpr
    ((Nat.mul_pos t.size.positive t.size.side_pos).trans_le t.size.block_fits)
  refine disjoint_left.mpr fun x hx hy => ?_
  have h : (t.w:ℝ) ≤ dist x x := (mem_filter.mp hy).2 _ (mem_union_left _ hx)
  rw [dist_self] at h
  exact hw.not_ge h

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid
end

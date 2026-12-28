module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Offset
import Mathlib.Tactic.Linarith

/-! Actual trial windows and the common parent grid. A shifted trial
lies in its assigned parent, and all potential trials lie in the
deterministic region, including those of unselected blocks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open Finset StatisticalMechanics Scale Budget.Geometry
open NonGaussian.Encounter (cube)
open Trial.Relay (offset offset_subset)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N)
    {Z D J : Finset Site} {c : Site} {i : ℕ}

def U (g : Gap c R D) (J : Finset Site) := core g J t.w
def W (g : Gap c R D) (J : Finset Site) := region g J t.w

def length (i : ℕ) := trialRadius t.r N t.α (step t.J) (t.height i)
def outerRadius (i : ℕ) := wallRadius t.r N t.α (step t.J) (t.height i)
def mesh (i : ℕ) := period t.r N (t.height i + step t.J)

def parent (o : Site) (i : ℕ) :=
  cube (corner (t.mesh i) (cell (t.mesh i) o)) (t.mesh i)

theorem radii (hi : i < t.f) :
    t.r ≤ t.length i ∧ t.length i < t.outerRadius i ∧ t.outerRadius i ≤ t.w := by
  have h := t.resolution.level t.stop hi
  have hk : t.r ≤ radius t.r N (i * step t.J) :=
    (radius_zero t.r N).symm.trans_le (radius_mono t.r t.size.one h.start)
  refine ⟨hk.trans h.radii.1.le,h.radii.2.1,h.radii.2.2.le.trans ?_⟩
  apply Nat.floor_le_of_le
  simpa only [one_mul] using! t.size.fits
    (by linarith only [t.large] : 1 ≤ N^t.β) (t.layer_bound _ (t.layer_mem hi)).2

theorem mesh_bound (hi : i < t.f) : 0 < t.mesh i ∧ t.mesh i ≤ t.w := by
  have hl := t.layer_bound _ (t.layer_mem hi)
  refine ⟨period_pos t.size.positive _ _,(Nat.cast_le (α := ℝ)).mp ?_⟩
  refine (period_bounds t.r t.size.one (t.resolution.reserve.le.trans hl.1)).2.trans ?_
  simpa only [one_mul] using! t.size.fits (by linarith only [t.large] : 1 ≤ N^t.β) hl.2

theorem covers (hi : i < t.f) (ω : t.Ω Z) {b : ↥(t.B Z)}
    (hb : b ∈ kept t.r (t.V Z) ω) :
    move (location t.r ω b) (box (2 * t.outerRadius i)) ⊆
      t.parent (location t.r ω b) i := by
  intro y hy
  have hm := t.layer_mem hi
  have hx := (t.layer_bound _ hm).1
  refine (cell_iff (t.mesh_bound hi).1).mp
    (kept_clear t.size.positive t.size.one hx hm ω hb ?_)
  have he := Bridge.in_cube.mp hy
  rw [Nat.cast_mul,Nat.cast_two] at he
  exact he.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by
    have := t.size.base
    positivity)) zero_le_two)

theorem covers_trial (hi : i < t.f) (ω : t.Ω Z) {b : ↥(t.B Z)}
    (hb : b ∈ kept t.r (t.V Z) ω) :
    offset (location t.r ω b) (t.length i) ⊆ t.parent (location t.r ω b) i := by
  refine (offset_subset _ _).trans (Subset.trans ?_ (t.covers hi ω hb))
  exact fun y hy => Bridge.in_cube.mpr ((Bridge.in_cube.mp hy).trans
    (Nat.cast_le.mpr (by have := (t.radii hi).2.1; omega)))

variable (g : Gap c R D)

theorem covers_parent (hw : 1 / g.width ≤ N^t.β) (hi : i < t.f)
    (ω : t.Ω (t.U g J)) (b : ↥(t.B (t.U g J))) :
    t.parent (location t.r ω b) i ⊆ t.W g J := by
  intro y hy
  have he := cell_dist (t.mesh_bound hi).1 ((cell_iff (t.mesh_bound hi).1).mpr hy)
  exact Geometry.support t.size.positive t.size.side_pos
    (t.size.width g.width_pos hw) t.size.block_fits ω b
    (Bridge.in_cube.mpr (he.trans (Nat.cast_le.mpr (t.mesh_bound hi).2)))

theorem covers_all (hw : 1 / g.width ≤ N^t.β) (hi : i < t.f)
    (ω : t.Ω (t.U g J)) (b : ↥(t.B (t.U g J))) :
    offset (location t.r ω b) (t.length i) ⊆ t.W g J := by
  obtain ⟨_,hl,hu⟩ := t.radii hi
  intro y hy
  have he := Bridge.in_cube.mp (offset_subset _ _ hy)
  exact Geometry.support t.size.positive t.size.side_pos
    (t.size.width g.width_pos hw) t.size.block_fits ω b
    (Bridge.in_cube.mpr (he.trans (Nat.cast_le.mpr (hl.le.trans hu))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
end

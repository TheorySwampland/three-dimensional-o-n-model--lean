module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Grid.Partition
import Mathlib.Tactic.Linarith

/-! A deterministic region for the true-box experiment. The pinned
record can be supplied separately from the endpoints of the gap. This
allows the same set of candidates in a finite volume with old readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry

open Finset StatisticalMechanics
open NonGaussian.Encounter (cube mem_cube)

variable {c x y z : Site} {R r k w : ℕ} {J D : Finset Site}

/-- Half-open lattice cell, including for negative coordinates. -/
def cell (r : ℕ) (x : Site) : Site := fun i => x i / (r : ℤ)

def corner (r : ℕ) (z : Site) : Site := fun i => z i * r

theorem cell_iff (hr : 0 < r) : cell r x = z ↔ x ∈ cube (corner r z) r := by
  simp only [cell, corner, funext_iff, mem_cube,
    Int.ediv_eq_iff_of_pos (show (0 : ℤ) < r by positivity)]

theorem cell_corner (hr : 0 < r) (z : Site) : cell r (corner r z) = z := by
  exact (cell_iff hr).mpr (mem_cube.mpr fun i => ⟨le_rfl, by omega⟩)

theorem cell_comp (r k : ℕ) (x : Site) : cell k (cell r x) = cell (r*k) x := by
  funext i
  simp only [cell, Int.ediv_ediv_of_nonneg (show (0:ℤ) ≤ r by positivity), Nat.cast_mul]

theorem corner_comp (r k : ℕ) (x : Site) : corner r (corner k x) = corner (r*k) x := by
  funext i
  simp only [corner, Nat.cast_mul, mul_assoc, mul_comm (k:ℤ) (r:ℤ)]

theorem cell_dist (hr : 0 < r) (h : cell r x = cell r y) : dist x y ≤ r := by
  rw [dist_pi_le_iff (Nat.cast_nonneg _)]
  intro i
  have hx := mem_cube.mp ((cell_iff hr).mp h) i
  have hy := mem_cube.mp ((cell_iff hr).mp (rfl : cell r y = cell r y)) i
  rw [Int.dist_eq]
  exact_mod_cast (show |x i - y i| ≤ (r:ℤ) from abs_le.mpr ⟨by omega,by omega⟩)

theorem cell_cover (hr : 0 < r) (x : Site) : x ∈ move (corner r (cell r x)) (box r) :=
  Bridge.in_cube.mpr (cell_dist hr (cell_corner hr _).symm)

/-- The central half of the original radial interval. -/
def belt (g : Gap c R D) :=
  ball c R (g.b - g.width / 4) \ ball c R (g.a + g.width / 4)

/-- All large blocks touching this core are sampled. -/
def core (g : Gap c R D) (J : Finset Site) (w : ℕ) :=
  (belt g).filter fun x => ∀ y ∈ J, 8 * (w:ℝ) < dist x y

/-- Exact observations and all trial readings stay inside this fixed set. -/
def region (g : Gap c R D) (J : Finset Site) (w : ℕ) :=
  g.middle.filter fun x => ∀ y ∈ J ∪ g.P, (w:ℝ) ≤ dist x y

variable {g : Gap c R D}

theorem region_middle : region g J w ⊆ g.middle := filter_subset _ _

theorem region_distance (hx : x ∈ region g J w) (hy : y ∈ J ∪ g.P) :
    (w:ℝ) ≤ ‖x-y‖ := by
  rw [← dist_eq_norm]
  exact (mem_filter.mp hx).2 y hy

/-- Leave room for the whole selected block and the largest parent box. -/
theorem nearby (h : 32 * (w:ℝ) ≤ g.width * R)
    (hx : x ∈ core g J w) (hy : dist x y ≤ 2 * (w:ℝ)) :
    y ∈ region g J w := by
  obtain ⟨hx,hj⟩ := mem_filter.mp hx
  have h₀ : 0 ≤ g.a := zero_le_one.trans g.one
  have h₁ : 0 ≤ g.low := h₀.trans g.first.le
  have h₂ : 0 ≤ g.high := h₁.trans g.second.le
  have hu : 0 ≤ g.b - g.width / 4 := by unfold Gap.width; linarith [g.lt]
  have hl : 0 ≤ g.a + g.width / 4 := by linarith [g.width_pos]
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
  have hi := (Bridge.in_ball hu).mp ha
  have ho := lt_of_not_ge (mt (Bridge.in_ball hl).mpr hb)
  have hxy := dist_triangle y x c
  rw [dist_comm y x] at hxy
  have hyx := dist_triangle x y c
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨(Bridge.in_ball h₂).mpr ?_, ?_⟩, ?_⟩
  · unfold Gap.high
    linarith only [h,hi,hy,hxy,Nat.cast_nonneg (α := ℝ) w]
  · rw [Bridge.in_ball h₁]
    unfold Gap.low
    linarith only [h,ho,hy,hyx,Nat.cast_nonneg (α := ℝ) w]
  intro z hz
  rcases mem_union.mp hz with hz | hz
  · linarith only [dist_triangle x y z, hj z hz, hy,Nat.cast_nonneg (α := ℝ) w]
  have hz' := (Bridge.in_ball h₀).mp (g.inside hz)
  linarith only [dist_triangle y z c,h,ho,hy,hyx,hz',Nat.cast_nonneg (α := ℝ) w]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry
end

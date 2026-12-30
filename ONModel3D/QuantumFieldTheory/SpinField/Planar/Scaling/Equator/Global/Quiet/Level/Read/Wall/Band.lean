module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Wall.Sparse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! In the middle of a fixed-ratio gap we may choose any cube wall.
Retain the part of this wall that lies near a pin, omitting spins
already present in the record. Read the rest as one separated set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall

open Finset StatisticalMechanics Prior.Sheet
open Window.Bridge (displacement in_cube)
open Window.Ramp (neighbor_ball)
open scoped Classical

variable {m n R s w : ℕ} {c x y : Site} {J P T : Finset Site}

structure Band (m : ℕ) (c : Site) (R : ℕ) (J P T : Finset Site) : Prop where
  pos : 0 < R
  room : move c (box (4*R)) ⊆ box m
  pins : J ⊆ move c (box (2*R))
  inner : P ⊆ move c (box R)
  outer : T ⊆ box m
  gap : Disjoint T (move c (box (R+R/2)))

def Heights (R s : ℕ) : Prop := R+R/4 ≤ s ∧ s ≤ R+R/2

def step (n : ℕ) : ℝ := (8*(n:ℝ))⁻¹
def reach (R n : ℕ) : ℕ := R/(8*n)+1

def away (c : Site) (s R n : ℕ) (J : Finset Site) :=
  ((shell c s) \ J).filter fun x => ∀ y ∈ J, step n * R ≤ dist x y

def near (c : Site) (s R n : ℕ) (J : Finset Site) :=
  (shell c s \ J) \ away c s R n J

theorem step_pos (hn : 0 < n) : 0 < step n := by unfold step; positivity

theorem step_bound (hn : 0 < n) : step n ≤ 1/8 := by
  rw [step,one_div]
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  exact inv_anti₀ (by norm_num) (by linarith only [h])

theorem step_reach (hn : 0 < n) : step n * R ≤ reach R n := by
  have h : R < (8*n)*(R/(8*n)+1) := Nat.lt_mul_div_succ _ (by positivity)
  rw [step,inv_mul_le_iff₀ (by positivity : (0:ℝ) < 8*n)]
  unfold reach
  exact_mod_cast h.le

theorem shell_dist (hx : x ∈ shell c s) : dist x c = (s:ℝ)+1 := by
  rw [shell,mem_sdiff,in_cube,in_cube,← displacement,Nat.cast_le,Nat.cast_le] at hx
  rw [← displacement]
  exact_mod_cast (show StatisticalMechanics.PhaseDiagram.Decay.Radial.rad (x-c) = s+1 by omega)

theorem near_inside : near c s R n J ⊆ shell c s := sdiff_subset.trans sdiff_subset
theorem away_inside : away c s R n J ⊆ shell c s :=
  (filter_subset _ _).trans sdiff_subset

theorem near_disjoint : Disjoint (J ∪ away c s R n J) (near c s R n J) :=
  disjoint_union_left.mpr ⟨sdiff_disjoint.symm.mono_right sdiff_subset,sdiff_disjoint.symm⟩

theorem near_pin (hn : 0 < n) (hx : x ∈ near c s R n J) :
    ∃ y ∈ J, dist x y ≤ reach R n := by
  obtain ⟨hx,hw⟩ := mem_sdiff.mp hx
  have h : ¬∀ y ∈ J, step n*R ≤ dist x y := fun h => hw (mem_filter.mpr ⟨hx,h⟩)
  obtain ⟨y,hy⟩ := not_forall.mp h
  obtain ⟨hy,h'⟩ := not_imp.mp hy
  exact ⟨y,hy,(not_le.mp h').le.trans (step_reach hn)⟩

theorem wall_parts (c : Site) (s R n : ℕ) (J : Finset Site) :
    away c s R n J ∪ near c s R n J = shell c s \ J :=
  union_sdiff_of_subset (filter_subset _ _)

namespace Band

variable (h : Band m c R J P T)
include h

theorem first : P ⊆ move c (box (2*R)) := h.inner.trans (cube_mono (by omega))
theorem inside : move c (box (2*R)) ⊆ box m := (cube_mono (by omega)).trans h.room

theorem shell_inside (hs : Heights R s) : shell c s ⊆ move c (box (2*R)) :=
  sdiff_subset.trans (cube_mono (by have := h.pos; have := hs.2; omega))

theorem shell_gap (hs : Heights R s) (hx : x ∈ shell c s) (hy : y ∈ P) :
    (R:ℝ)/8 < dist x y := by
  have ht := dist_triangle x y c
  rw [shell_dist hx] at ht
  have hl : 9*(R:ℝ) < 8*((s:ℝ)+1) := by
    exact_mod_cast (show 9*R < 8*(s+1) by have := hs.1; omega)
  linarith only [hl,ht,in_cube.mp (h.inner hy)]

theorem shell_apart (hs : Heights R s) : Disjoint P (shell c s) :=
  disjoint_left.mpr fun _ hy hx => (div_pos (Nat.cast_pos.mpr h.pos) (by norm_num : (0:ℝ) < 8)).not_ge
    ((h.shell_gap hs hx hy).le.trans_eq (dist_self _))

theorem separation (hs : Heights R s) (hn : 0 < n) (hx : x ∈ away c s R n J)
    (hy : y ∈ J ∪ P) : step n*R ≤ dist x y := by
  rcases mem_union.mp hy with hy|hy
  · exact (mem_filter.mp hx).2 y hy
  refine le_trans ?_ (h.shell_gap hs (away_inside hx) hy).le
  linarith only [mul_le_mul_of_nonneg_right (step_bound hn) (Nat.cast_nonneg (α := ℝ) R)]

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall
end

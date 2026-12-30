module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Cubes, lattice boxes and tiles in coordinates. A cube minus a box and
a tile inside a box are finite unions of rectangles. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open Finset StatisticalMechanics NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction (cubeWall)
open Block (width center tile index mem_tile index_mem)
open Chain.Scale.Report.Gain.Carrier (cuboid)

variable {a b z x : Site} {L k : ℕ}

theorem mem_cube_iff {c x : Site} {n : ℕ} :
    x ∈ move c (box n) ↔ ∀ i, c i - n ≤ x i ∧ x i ≤ c i + n := by
  have h := mem_move (Λ := box n) c (x-c)
  rw [show c + (x-c) = x by abel] at h
  rw [h,PhaseDiagram.Pressure.box_mem_iff]
  refine forall_congr' fun i => ?_
  rw [Pi.sub_apply]
  omega

theorem mem_cuboid_iff : x ∈ cuboid a b ↔ ∀ i, a i < x i ∧ x i < b i := by
  simp only [cuboid,Fintype.mem_piFinset,mem_Ioo]

theorem wide (L : ℕ) : width (3*L+1) = 3 * width L := by unfold width; omega

theorem center_wide (z v : Site) (L : ℕ) : center z (3*L+1) v = center z L (3 • v) := by
  rw [center,center,wide,mul_comm,mul_smul]

theorem center_apply (z v : Site) (L : ℕ) (i : Fin 3) :
    center z (3*L+1) v i = z i + 3 * (width L:ℤ) * v i := by
  rw [center,wide]
  change z i + (3 * width L) • v i = _
  rw [nsmul_eq_mul]
  push_cast
  ring

theorem mem_shell {v : Site} : v ∈ cubeWall k ↔ v ∈ box k ∧ v ∉ box (k-1) := mem_sdiff

theorem mem_box_iff {v : Site} {n : ℕ} : v ∈ box n ↔ ∀ i, -(n:ℤ) ≤ v i ∧ v i ≤ n :=
  PhaseDiagram.Pressure.box_mem_iff _ _

theorem far_coordinate {v : Site} (hk : 1 ≤ k) (hv : v ∉ box (k-1)) :
    ∃ i, (k:ℤ) ≤ v i ∨ v i ≤ -(k:ℤ) := by
  rw [PhaseDiagram.Pressure.box_mem_iff] at hv
  push Not at hv
  obtain ⟨i,hi⟩ := hv
  refine ⟨i,?_⟩
  by_cases h : -((k-1 : ℕ):ℤ) ≤ v i
  · have := hi h
    omega
  · omega

/-- Neighbouring sites lie in tiles with neighbouring indices. -/
theorem index_step (z : Site) (n : ℕ) (e : Site × Fin 3) (i : Fin 3) :
    index z n e.1 i ≤ index z n (target e) i ∧ index z n (target e) i ≤ index z n e.1 i + 1 := by
  have hw : (0:ℤ) < width n := by exact_mod_cast Block.width_pos n
  have hw' : (1:ℤ) ≤ width n := hw
  have ht : e.1 i ≤ target e i ∧ target e i ≤ e.1 i + 1 := by
    by_cases hi : i = e.2 <;> simp [target,hi]
  unfold index
  constructor
  · exact Int.ediv_le_ediv hw (by omega)
  · rw [← Int.add_mul_ediv_right _ 1 hw.ne']
    exact Int.ediv_le_ediv hw (by omega)

theorem apart_shell (hk : 1 ≤ k) {I O : Finset Site} (hI : ∀ x ∈ I, index z L x ∈ box (k-1))
    (hO : ∀ x ∈ O, index z L x ∉ box k) : Apart I O := by
  refine disjoint_left.mpr fun e hi ho => ?_
  have out {x y : Site} (hx : index z L x ∈ box (k-1)) (h : ∀ i, |index z L y i - index z L x i| ≤ 1) :
      index z L y ∈ box k := by
    rw [PhaseDiagram.Pressure.box_mem_iff] at hx ⊢
    intro i
    have h₁ := hx i
    have h₂ := abs_le.mp (h i)
    omega
  have same {x : Site} (hx : index z L x ∈ box (k-1)) : index z L x ∈ box k := out hx fun i => by simp
  have step (i : Fin 3) := index_step z L e i
  rcases mem_incident.mp hi with h | h <;> rcases mem_incident.mp ho with h' | h'
  · exact hO _ h' (same (hI _ h))
  · exact hO _ h' (out (hI _ h) fun i => by have := step i; rw [abs_le]; omega)
  · exact hO _ h' (out (hI _ h) fun i => by have := step i; rw [abs_le]; omega)
  · exact hO _ h' (same (hI _ h))

/-- The part of a cube beyond one face of a lattice box. -/
def side (o : Site) (n : ℕ) (a b : Site) (p : Fin 3 × Bool) : Site × Site :=
  (fun i => if i = p.1 ∧ p.2 then max (o i - n) (b i) else o i - n,
    fun i => if i = p.1 ∧ ¬ p.2 then min (o i + n) (a i) else o i + n)

/-- The part of a smaller cube in a cube and a lattice box. -/
def cell (o : Site) (n : ℕ) (a b : Site) (c : Site) (r : ℕ) : Site × Site :=
  (fun i => max (o i - n) (max (c i - r) (a i + 1)),fun i => min (o i + n) (min (c i + r) (b i - 1)))

theorem mem_side {o : Site} {n : ℕ} :
    (∃ p, x ∈ Layer.rect (side o n a b p)) ↔ x ∈ move o (box n) ∧ x ∉ cuboid a b := by
  simp only [Layer.Ramp.mem_rect,side]
  rw [mem_cube_iff,mem_cuboid_iff]
  constructor
  · rintro ⟨⟨i,c⟩,h⟩
    refine ⟨fun j => ?_,fun hh => ?_⟩
    · have := h j
      cases c <;> by_cases hj : j = i <;> simp [hj] at this ⊢ <;> omega
    · have h₁ := h i
      have h₂ := hh i
      cases c <;> simp at h₁ <;> omega
  · rintro ⟨h,hn⟩
    obtain ⟨i,hi⟩ := not_forall.mp hn
    by_cases hc : a i < x i
    · refine ⟨(i,true),fun j => ?_⟩
      have := h j
      by_cases hj : j = i
      · subst hj
        simp
        omega
      · simp [hj]
        omega
    · refine ⟨(i,false),fun j => ?_⟩
      have := h j
      by_cases hj : j = i
      · subst hj
        simp
        omega
      · simp [hj]
        omega

theorem mem_cell {o c : Site} {n r : ℕ} :
    x ∈ Layer.rect (cell o n a b c r) ↔ x ∈ move o (box n) ∧ x ∈ move c (box r) ∧ x ∈ cuboid a b := by
  rw [Layer.Ramp.mem_rect,mem_cube_iff,mem_cube_iff,mem_cuboid_iff,← forall_and,← forall_and]
  refine forall_congr' fun i => ?_
  simp only [cell]
  omega

theorem box_card (n : ℕ) : (box n).card = (2*n+1)^3 := by
  simp only [box,Fintype.card_piFinset,Int.card_Icc,prod_const,card_univ,Fintype.card_fin]
  congr 1
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

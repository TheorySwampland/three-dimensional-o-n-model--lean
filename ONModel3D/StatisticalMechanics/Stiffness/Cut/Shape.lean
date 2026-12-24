module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Part
import Mathlib.Tactic.Linarith

/-! The position of a rough cut in its box. The frontier lies in the middle part
of the band, so cubes which are small compared with the band and touch the
frontier stay in the band, and sites outside the band are far from the frontier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut

open Directional (adjacent mem_adjacent)

variable {M n r : ℕ} {w : Finset Site → ℝ} {S : Finset Site} {x y : Site}

theorem mem_cell : y ∈ cell x r ↔ ∀ i, |y i - x i| ≤ r := by
  simp only [cell, Finset.mem_Icc, Pi.le_def, ← forall_and, abs_le]
  exact forall_congr' fun i => by constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega

theorem mem_cell_comm : y ∈ cell x r ↔ x ∈ cell y r := by
  simp only [mem_cell, abs_sub_comm]

theorem self_mem_cell (x : Site) (r : ℕ) : x ∈ cell x r := mem_cell.mpr fun i => by simp

theorem cell_mono (x : Site) {r s : ℕ} (h : r ≤ s) : cell x r ⊆ cell x s := fun y hy =>
  mem_cell.mpr fun i => (mem_cell.mp hy i).trans (by exact_mod_cast h)

theorem mem_box : x ∈ box M ↔ ∀ i, |x i| ≤ M := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

theorem rim_le_iff {c : ℤ} : c ≤ rim M x ↔
    c ≤ x 0 ∧ c ≤ M - x 0 ∧ c ≤ M - |x 1| ∧ c ≤ M - |x 2| := by
  simp only [rim, le_min_iff, and_assoc]

/-- The distance to the faces has Lipschitz constant one. -/
theorem rim_le_of_mem_cell (h : y ∈ cell x r) : rim M x - r ≤ rim M y := by
  have h1 := rim_le_iff.mp (le_refl (rim M x))
  have h2 := mem_cell.mp h
  have e0 := h2 0
  have e1 := h2 1
  have e2 := h2 2
  have a1 := abs_sub_abs_le_abs_sub (y 1) (x 1)
  have a2 := abs_sub_abs_le_abs_sub (y 2) (x 2)
  rw [abs_le] at e0
  refine rim_le_iff.mpr ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem mem_box_of_rim (h : 0 ≤ rim M x) : x ∈ box M := by
  have h1 := rim_le_iff.mp h
  refine mem_box.mpr fun i => ?_
  fin_cases i
  · exact abs_le.mpr ⟨by change _ ≤ x 0; omega, by change x 0 ≤ _; omega⟩
  · change |x 1| ≤ _; omega
  · change |x 2| ≤ _; omega

theorem mem_outer : x ∈ outer M ↔ 0 ≤ rim M x :=
  ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨mem_box_of_rim h, h⟩⟩

theorem mem_inner : x ∈ inner M n ↔ (n:ℤ) ≤ rim M x :=
  ⟨fun h => (Finset.mem_filter.mp h).2, fun h =>
    Finset.mem_filter.mpr ⟨mem_box_of_rim ((Int.natCast_nonneg n).trans h), h⟩⟩

theorem inner_subset_outer (M n : ℕ) : inner M n ⊆ outer M := fun _ h =>
  mem_outer.mpr ((Int.natCast_nonneg n).trans (mem_inner.mp h))

/-- The large square of the last plane lies in the part which is always kept. -/
theorem patch_subset_inner (h : 2 * n ≤ M) : patch n (M/2) ⊆ (inner M n : Set Site) := by
  rintro x ⟨h0, h1, h2⟩
  exact Finset.mem_coe.mpr (mem_inner.mpr (rim_le_iff.mpr ⟨by omega, by omega, by omega, by omega⟩))

theorem mem_cell_of_adjacent (h : y ∈ adjacent x) : y ∈ cell x 1 := by
  refine mem_cell.mpr fun i => ?_
  rcases mem_adjacent.mp h with ⟨j, rfl | rfl⟩ <;> by_cases hij : i = j
  all_goals simp [hij]

theorem frontier_subset (S : Finset Site) : frontier S ⊆ S := Finset.filter_subset _ _

namespace IsMixture

theorem subset_outer (h : IsMixture M n w) (hS : w S ≠ 0) : S ⊆ outer M := fun x hx =>
  mem_outer.mpr (by have := h.inside S hS x hx; omega)

theorem inner_subset (h : IsMixture M n w) (hS : w S ≠ 0) : inner M n ⊆ S := fun x hx =>
  h.filled S hS x (by have := mem_inner.mp hx; omega)

theorem subset_box (h : IsMixture M n w) (hS : w S ≠ 0) : S ⊆ box M := fun _ hx =>
  mem_box_of_rim (mem_outer.mp (h.subset_outer hS hx))

theorem rim_frontier (h : IsMixture M n w) (hS : w S ≠ 0) (hx : x ∈ frontier S) :
    (n:ℤ) ≤ 4 * rim M x ∧ 4 * rim M x < 3 * n + 4 := by
  obtain ⟨hx, y, hy, hn⟩ := Finset.mem_filter.mp hx
  refine ⟨h.inside S hS x hx, ?_⟩
  have h1 : ¬3 * (n:ℤ) ≤ 4 * rim M y := fun hc => hn (h.filled S hS y hc)
  have h2 := rim_le_of_mem_cell (M := M) (mem_cell_of_adjacent hy)
  push_cast at h2
  omega

/-- Small cubes at the frontier stay between the two extreme sets. -/
theorem between (h : IsMixture M n w) (hS : w S ≠ 0) (hr : 8 * r + 4 < n) (hx : IsNear S x r) :
    S ∪ cell x r ⊆ outer M ∧ inner M n ⊆ S \ cell x r := by
  obtain ⟨y, hy, hxy⟩ := hx
  have h1 := h.rim_frontier hS hy
  have h2 := rim_le_of_mem_cell (M := M) hxy
  have h3 := rim_le_of_mem_cell (M := M) (mem_cell_comm.mp hxy)
  constructor
  · refine Finset.union_subset (h.subset_outer hS) fun z hz => mem_outer.mpr ?_
    have h4 := rim_le_of_mem_cell (M := M) hz
    omega
  · refine fun z hz => Finset.mem_sdiff.mpr ⟨h.inner_subset hS hz, fun hc => ?_⟩
    have h4 := rim_le_of_mem_cell (M := M) (mem_cell_comm.mp hc)
    have h5 := mem_inner.mp hz
    omega

/-- Sites outside the band are far from the frontier. -/
theorem disjoint_of_notMem_band (h : IsMixture M n w) (hS : w S ≠ 0) (hr : 4 * r + 4 < n)
    (hx : x ∉ band M n) : Disjoint (frontier S) (cell x r) := by
  refine Finset.disjoint_left.mpr fun y hy hc => hx ?_
  have h1 := h.rim_frontier hS hy
  have h2 := rim_le_of_mem_cell (M := M) hc
  have h3 := rim_le_of_mem_cell (M := M) (mem_cell_comm.mp hc)
  exact ⟨by omega, by omega⟩

/-- Sites outside a larger box are far from the frontier. -/
theorem disjoint_of_notMem_box (h : IsMixture M n w) (hS : w S ≠ 0) {i : Fin 3}
    (hx : (M:ℤ) + r < |x i|) : Disjoint S (cell x r) := by
  refine Finset.disjoint_left.mpr fun y hy hc => ?_
  have h1 := mem_box.mp (h.subset_box hS hy) i
  have h2 := mem_cell.mp hc i
  have h3 := abs_sub_abs_le_abs_sub (x i) (y i)
  rw [abs_sub_comm] at h3
  omega

end IsMixture

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut
end

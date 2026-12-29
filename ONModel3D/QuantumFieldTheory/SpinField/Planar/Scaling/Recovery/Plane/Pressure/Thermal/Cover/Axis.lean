module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Cover.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-! At each radius the axis mesh covers the central interval, the two
safety strips, or the two endpoint neighborhoods. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Axis

open Finset

def whole (N r : ℕ) := grid r 0 N

def middle (N r : ℕ) := grid r (8*r) (N-8*r)

def strip (N r : ℕ) :=
  grid r (8*r) (min (16*r) (N-8*r)) ∪ grid r (max (8*r) (N-16*r)) (N-8*r)

def edge (N r : ℕ) := grid r 0 (min (16*r) N) ∪ grid r (N-16*r) N

def bare (N : ℕ) := range (min 8 N) ∪ Ico (N-8) N

theorem whole_mem {N r x : ℕ} (h : x ∈ whole N r) : x < N := (grid_mem h).2

theorem middle_safe {N r x : ℕ} (h : x ∈ middle N r) : 8*r ≤ x ∧ x+8*r < N := by
  have hx := grid_mem h
  exact ⟨hx.1,by omega⟩

theorem middle_mem {N r x : ℕ} (h : x ∈ middle N r) : x < N := by
  have hx := middle_safe h
  omega

theorem strip_safe {N r x : ℕ} (h : x ∈ strip N r) : 8*r ≤ x ∧ x+8*r < N := by
  rcases mem_union.mp h with hx | hx
  · have hx := grid_mem hx
    have ht := hx.2.trans_le (min_le_right (16*r) (N-8*r))
    exact ⟨hx.1,by omega⟩
  · have hx := grid_mem hx
    exact ⟨(le_max_left _ _).trans hx.1,by omega⟩

theorem strip_mem {N r x : ℕ} (h : x ∈ strip N r) : x < N := by
  have hx := strip_safe h
  omega

theorem edge_mem {N r x : ℕ} (h : x ∈ edge N r) : x < N := by
  rcases mem_union.mp h with hx | hx
  · exact (grid_mem hx).2.trans_le (min_le_right _ _)
  · exact (grid_mem hx).2

theorem bare_mem {N x : ℕ} (h : x ∈ bare N) : x < N := by
  rcases mem_union.mp h with hx | hx
  · exact (mem_range.mp hx).trans_le (min_le_right _ _)
  · exact (mem_Ico.mp hx).2

theorem whole_cover {N r x : ℕ} (hr : 0 < r) (hx : x < N) :
    ∃ y ∈ whole N r, y ≤ x ∧ x < y+r := grid_cover hr (Nat.zero_le x) hx

theorem middle_cover {N r x : ℕ} (hr : 0 < r) (hx : x < N) (hd : 8*r ≤ depth N x) :
    ∃ y ∈ middle N r, y ≤ x ∧ x < y+r := by
  obtain ⟨hl,hh⟩ := depth_iff hx |>.mp hd
  exact grid_cover hr hl (by omega)

theorem strip_cover {N r x : ℕ} (hr : 0 < r) (hx : x < N)
    (hl : 8*r ≤ depth N x) (hh : depth N x < 16*r) : ∃ y ∈ strip N r, y ≤ x ∧ x < y+r := by
  obtain ⟨ha,hb⟩ := depth_iff hx |>.mp hl
  have h₁ : x < N-8*r := by omega
  rw [depth,min_lt_iff] at hh
  rcases hh with hh | hh
  · obtain ⟨y,hy,h⟩ := grid_cover hr ha (lt_min hh h₁)
    exact ⟨y,mem_union_left _ hy,h⟩
  · have h₂ : max (8*r) (N-16*r) ≤ x := max_le ha (by omega)
    obtain ⟨y,hy,h⟩ := grid_cover hr h₂ h₁
    exact ⟨y,mem_union_right _ hy,h⟩

theorem edge_cover {N r x : ℕ} (hr : 0 < r) (hx : x < N) (hd : depth N x < 16*r) :
    ∃ y ∈ edge N r, y ≤ x ∧ x < y+r := by
  rw [depth,min_lt_iff] at hd
  rcases hd with hd | hd
  · obtain ⟨y,hy,h⟩ := grid_cover hr (Nat.zero_le x) (lt_min hd hx)
    exact ⟨y,mem_union_left _ hy,h⟩
  · obtain ⟨y,hy,h⟩ := grid_cover hr (show N-16*r ≤ x by omega) hx
    exact ⟨y,mem_union_right _ hy,h⟩

theorem bare_cover {N x : ℕ} (hx : x < N) (hd : depth N x < 8) : x ∈ bare N := by
  rw [depth,min_lt_iff] at hd
  rcases hd with hd | hd
  · exact mem_union_left _ (mem_range.mpr (lt_min hd hx))
  · exact mem_union_right _ (mem_Ico.mpr ⟨by omega,hx⟩)

theorem card_whole {N r : ℕ} (hr : 0 < r) (hN : r ≤ N) :
    ((whole N r).card : ℝ) ≤ 2*(N : ℝ)/r := card_grid_real hr le_rfl hN

theorem card_middle (N : ℕ) {r : ℕ} (hr : 0 < r) :
    ((middle N r).card : ℝ) ≤ 2*(N : ℝ)/r := by
  by_cases h : r ≤ N
  · exact card_grid_real hr (Nat.sub_le _ _) h
  · have hm : middle N r = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hx := middle_safe hx
      omega
    rw [hm,card_empty,Nat.cast_zero]
    exact div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem card_strip (N : ℕ) {r : ℕ} (hr : 0 < r) : (strip N r).card ≤ 34 := by
  exact (card_union_le _ _).trans (Nat.add_le_add (card_grid_width hr (C := 16) (by omega))
    (card_grid_width hr (C := 16) (by omega)))

theorem card_edge (N : ℕ) {r : ℕ} (hr : 0 < r) : (edge N r).card ≤ 34 := by
  exact (card_union_le _ _).trans (Nat.add_le_add (card_grid_width hr (C := 16) (by omega))
    (card_grid_width hr (C := 16) (by omega)))

theorem card_bare (N : ℕ) : (bare N).card ≤ 16 := by
  refine (card_union_le _ _).trans ?_
  rw [card_range,Nat.card_Ico]
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Axis
end

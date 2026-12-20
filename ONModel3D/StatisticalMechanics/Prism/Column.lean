module

public import ONModel3D.StatisticalMechanics.Translation
public import ONModel3D.StatisticalMechanics.LayerChain.Cube

/-! Finite prisms of cross-section B. The length counts steps between
the endpoints, so a column of length n has n+1 levels. See ising-ii/center.md,
line 3, and prism/bridge.md, lines 3–8, 21–30 and 40–49. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism

open PhaseDiagram.Pressure

def level (k : Fin 3) (B : Finset Site) (t : ℤ) : Finset Site :=
  move (Pi.single k t) B

def column (k : Fin 3) (B : Finset Site) (t : ℤ) (n : ℕ) : Finset Site :=
  (Finset.range (n + 1)).biUnion fun j => level k B (t + j)

variable {k : Fin 3} {B : Finset Site} {t : ℤ} {m n : ℕ} {x : Site}

theorem mem_level : x ∈ level k B t ↔ x - Pi.single k t ∈ B := by
  have hm := mem_move (Λ := B) (Pi.single k t) (x - Pi.single k t)
  rw [add_comm, sub_add_cancel] at hm
  exact hm

theorem mem_level_iff (hB : ∀ x ∈ B, x k = 0) :
    x ∈ level k B t ↔ x k = t ∧ x - Pi.single k (x k) ∈ B := by
  rw [mem_level]
  constructor
  · intro hx
    have he := hB _ hx
    rw [Pi.sub_apply, Pi.single_eq_same, sub_eq_zero] at he
    exact ⟨he, he.symm ▸ hx⟩
  · rintro ⟨rfl, hx⟩
    exact hx

theorem mem_column :
    x ∈ column k B t n ↔ ∃ j : ℕ, j ≤ n ∧ x ∈ level k B (t + j) := by
  simp only [column, Finset.mem_biUnion, Finset.mem_range_succ_iff]

theorem mem_column_iff (hB : ∀ x ∈ B, x k = 0) :
    x ∈ column k B t n ↔
      t ≤ x k ∧ x k ≤ t + n ∧ x - Pi.single k (x k) ∈ B := by
  simp only [mem_column, mem_level_iff hB]
  constructor
  · rintro ⟨j, hj, hk, hx⟩
    exact ⟨by omega, by omega, hx⟩
  · rintro ⟨hl, hu, hx⟩
    exact ⟨(x k - t).toNat, by omega, by omega, hx⟩

theorem level_subset_column (k : Fin 3) (B : Finset Site) (t : ℤ) (hm : m ≤ n) :
    level k B (t + m) ⊆ column k B t n :=
  fun _ hx => mem_column.mpr ⟨m, hm, hx⟩

theorem column_zero (k : Fin 3) (B : Finset Site) (t : ℤ) :
    column k B t 0 = level k B t := by
  ext x
  simp [mem_column]

/-- Split along the adjacent levels at distances m and m+1 from the bottom. -/
theorem column_split (k : Fin 3) (B : Finset Site) (t : ℤ) (m n : ℕ) :
    column k B t (m + 1 + n) = column k B t m ∪ column k B (t + m + 1) n := by
  ext x
  simp only [Finset.mem_union, mem_column]
  constructor
  · rintro ⟨j, hj, hx⟩
    by_cases h : j ≤ m
    · exact .inl ⟨j, h, hx⟩
    · refine .inr ⟨j - (m + 1), by omega, ?_⟩
      rwa [show t + m + 1 + (↑(j - (m + 1)) : ℤ) = t + j by omega]
  · rintro (⟨j, hj, hx⟩ | ⟨j, hj, hx⟩)
    · exact ⟨j, by omega, hx⟩
    · refine ⟨m + 1 + j, by omega, ?_⟩
      rwa [show t + (↑(m + 1 + j) : ℤ) = t + m + 1 + j by omega]

theorem column_succ (k : Fin 3) (B : Finset Site) (t : ℤ) (n : ℕ) :
    column k B t (n + 1) = column k B t n ∪ level k B (t + n + 1) := by
  simpa only [Nat.add_zero, column_zero] using column_split k B t n 0

theorem column_split_front (k : Fin 3) (B : Finset Site) (t : ℤ) (n : ℕ) :
    column k B t (n + 1) = level k B t ∪ column k B (t + 1) n := by
  simpa only [Nat.zero_add, Nat.cast_zero, add_zero, column_zero, Nat.add_comm 1 n] using
    column_split k B t 0 n

theorem disjoint_split (hB : ∀ x ∈ B, x k = 0) (t : ℤ) (m n : ℕ) :
    Disjoint (column k B t m) (column k B (t + m + 1) n) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hl := (mem_column_iff hB).mp hx
  have hr := (mem_column_iff hB).mp hy
  omega

theorem disjoint_last (hB : ∀ x ∈ B, x k = 0) (t : ℤ) (n : ℕ) :
    Disjoint (column k B t n) (level k B (t + n + 1)) := by
  simpa only [column_zero] using disjoint_split hB t n 0

theorem disjoint_front (hB : ∀ x ∈ B, x k = 0) (t : ℤ) (n : ℕ) :
    Disjoint (level k B t) (column k B (t + 1) n) := by
  simpa only [Nat.cast_zero, add_zero, column_zero] using disjoint_split hB t 0 n

theorem face_flat (k : Fin 3) (L : ℕ) : ∀ x ∈ LayerChain.face k L, x k = 0 :=
  fun _ hx => (Finset.mem_filter.mp hx).2

theorem column_face (k : Fin 3) (L : ℕ) :
    column k (LayerChain.face k L) (-(L : ℤ)) (2 * L) = box L := by
  ext x
  rw [mem_column_iff (face_flat k L), LayerChain.face, Finset.mem_filter,
    box_mem_iff, box_mem_iff]
  constructor
  · rintro ⟨hl, hu, hb, _⟩ d
    by_cases hd : d = k
    · subst d
      omega
    · simpa only [Pi.sub_apply, Pi.single_eq_of_ne hd, sub_zero] using hb d
  · intro hx
    have hk := hx k
    refine ⟨hk.1, by omega, fun d => ?_, by simp⟩
    by_cases hd : d = k
    · simp [hd]
    · simpa only [Pi.sub_apply, Pi.single_eq_of_ne hd, sub_zero] using hx d

end QFTModel.ONModel3D.StatisticalMechanics.Prism
end

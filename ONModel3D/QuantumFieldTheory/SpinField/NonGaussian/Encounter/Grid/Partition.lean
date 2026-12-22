module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Definition

/-! Half-open integer cubes used in the recursion of large-charge/encounter.md.
Each site occurs in one child, including sites on an internal face. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter

variable {o x : Site} {r l L R : ℕ} {A : Finset Site}

theorem mem_cube : x ∈ cube o r ↔ ∀ a, o a ≤ x a ∧ x a < o a + r := by
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Ico]

theorem cube_card (o : Site) (r : ℕ) : (cube o r).card = r ^ 3 := by
  simp [cube, Fintype.card_piFinset, Int.card_Ico]

theorem cube_one (o : Site) : cube o 1 = {o} := by
  ext x
  rw [mem_cube, Finset.mem_singleton]
  constructor
  · intro hx
    funext a
    have := hx a
    omega
  · rintro rfl a
    omega

/-- Lower corner of child i, measured in units of l. -/
def child (o : Site) (l : ℕ) (i : Fin 3 → Fin L) : Site :=
  fun a => o a + (((i a).val * l : ℕ) : ℤ)

theorem child_cube_subset (o : Site) (l : ℕ) (i : Fin 3 → Fin L) :
    cube (child o l i) l ⊆ cube o (L * l) := by
  intro x hx
  refine mem_cube.mpr fun a => ?_
  have h := mem_cube.mp hx a
  have h' := Nat.mul_le_mul_right l (Nat.succ_le_of_lt (i a).isLt)
  rw [Nat.succ_mul] at h'
  unfold child at h
  omega

theorem exists_child (hl : 1 ≤ l) (hx : x ∈ cube o (L * l)) :
    ∃ i : Fin 3 → Fin L, x ∈ cube (child o l i) l := by
  let d (a : Fin 3) := (x a - o a).toNat
  have hi (a : Fin 3) : d a / l < L := by
    have h := mem_cube.mp hx a
    refine (Nat.div_lt_iff_lt_mul hl).mpr ?_
    unfold d
    omega
  refine ⟨fun a => ⟨d a / l, hi a⟩, mem_cube.mpr fun a => ?_⟩
  have h := mem_cube.mp hx a
  have hd : (d a : ℤ) = x a - o a := by unfold d; omega
  have h₁ := Nat.div_mul_le_self (d a) l
  have h₂ := (Nat.div_lt_iff_lt_mul hl).mp (Nat.lt_succ_self (d a / l))
  rw [Nat.succ_mul] at h₂
  simp only [child]
  omega

theorem child_unique {i j : Fin 3 → Fin L} (hi : x ∈ cube (child o l i) l)
    (hj : x ∈ cube (child o l j) l) : i = j := by
  funext a
  apply Fin.ext
  have h := mem_cube.mp hi a
  have h' := mem_cube.mp hj a
  unfold child at h h'
  rcases lt_trichotomy (i a).val (j a).val with ht | he | ht
  · have hu := Nat.mul_le_mul_right l (Nat.succ_le_of_lt ht)
    rw [Nat.succ_mul] at hu
    omega
  · exact he
  · have hu := Nat.mul_le_mul_right l (Nat.succ_le_of_lt ht)
    rw [Nat.succ_mul] at hu
    omega

/-- Exact partition of the count, with the restriction imposed before subdivision. -/
theorem card_children (hl : 1 ≤ l) (hA : A ⊆ cube o (L * l)) :
    A.card = ∑ i : Fin 3 → Fin L, (A ∩ cube (child o l i) l).card := by
  let D (i : Fin 3 → Fin L) := A ∩ cube (child o l i) l
  have hcover : A = Finset.univ.biUnion D := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := exists_child hl (hA hx)
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_inter.mpr ⟨hx,hi⟩⟩
    · intro hx
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_inter.mp hi).1
  have hd : ((Finset.univ : Finset (Fin 3 → Fin L)) : Set (Fin 3 → Fin L)).PairwiseDisjoint D := by
    intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun _ hi hj =>
      hij (child_unique (Finset.mem_inter.mp hi).2 (Finset.mem_inter.mp hj).2)
  exact (congrArg Finset.card hcover).trans (Finset.card_biUnion hd)

/-- The top grid uses (3L)³ children of side r to contain the centered box. -/
theorem cover_box (hR : R < L * r) (hA : A ⊆ box R) :
    A.card ≤ ∑ i : Fin 3 → Fin (3 * L),
      (A ∩ cube (child (fun _ => -(R : ℤ)) r i) r).card := by
  have hr : 1 ≤ r := by
    by_contra! h
    have : r = 0 := by omega
    simp [this] at hR
  refine (card_children (o := fun _ => -(R : ℤ)) (L := 3 * L) hr ?_).le
  intro x hx
  refine mem_cube.mpr fun a => ?_
  have h := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (hA hx) a)
  rw [Nat.mul_assoc]
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter

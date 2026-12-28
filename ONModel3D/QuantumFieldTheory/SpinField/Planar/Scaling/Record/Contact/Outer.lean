module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Sites

/-! Reading each bridge from both endpoints. The exposed part
stops just before the first entrance on each side. An excursion
between any two visits to a small ball is tested in word order. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

open scoped Classical

variable {N : ℕ}

abbrev Index (u : Leg N) := Fin u.2.length

@[expose] def site (u : Leg N) (i : Index u) : Site := (u.2.get i).val

/-- The ranges of the two read prefixes, excluding their entrance sites. -/
@[expose] def outer (z : Site) (r : ℝ) (u : Leg N) : Set Site :=
  {x | ∃ i : Index u, site u i = x ∧
    ((∀ k ≤ i, r < dist (site u k) z) ∨ (∀ k ≥ i, r < dist (site u k) z))}

/-- A macroscopic excursion between two visits near the mark. -/
@[expose] def Return (x : Site) (r R : ℝ) (u : Leg N) : Prop :=
  ∃ i j k : Index u, i ≤ j ∧ j ≤ k ∧ dist (site u i) x ≤ r ∧
    R ≤ dist (site u j) x ∧ dist (site u k) x ≤ r

/-- Every segment from any occurrence of the mark to a common
site stays inside the inner ball about the common center. -/
@[expose] def Inside (x y q : Site) (L : ℝ) (u : Leg N) : Prop :=
  ∀ i j k : Index u, i ≤ j → j ≤ k →
    (site u i = y ∨ site u i = q) → (site u k = y ∨ site u k = q) →
    dist (site u j) x < L

/-- No common point inside the intermediate ball is visited on an
outer arm of either marked bridge. -/
@[expose] def Clear (x y : Site) (S L : ℝ) (u v : Leg N) : Prop :=
  ∀ q ∈ common u v, dist q x ≤ S → Inside x x q L u ∧ Inside x y q L v

variable {u v : Leg N} {x y z q : Site} {r R L D : ℝ}

theorem outer_mem (hq : q ∈ outer z r u) : q ∈ u.2.toFinset.image Subtype.val := by
  obtain ⟨i,hi,_⟩ := hq
  exact Finset.mem_image.mpr ⟨_,List.mem_toFinset.mpr (List.get_mem _ i),hi⟩

theorem middle_close (hq : q ∈ u.2.toFinset.image Subtype.val)
    (hm : q ∉ outer z r u) (hx : dist x z ≤ D) (hn : ¬ Return x (r+D) R u) :
    dist q x < R := by
  obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hq
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hp)
  have hj' : site u j = q := (congrArg Subtype.val hj).trans he
  have hl : ¬ ∀ i ≤ j, r < dist (site u i) z :=
    fun ht => hm ⟨j,hj',.inl ht⟩
  have hr : ¬ ∀ k ≥ j, r < dist (site u k) z :=
    fun ht => hm ⟨j,hj',.inr ht⟩
  push Not at hl hr
  obtain ⟨i,hi,hi'⟩ := hl
  obtain ⟨k,hk,hk'⟩ := hr
  exact lt_of_not_ge fun hg => hn ⟨i,j,k,hi,hk,
    (dist_triangle_right ..).trans (add_le_add hi' hx),hj'.symm ▸ hg,
    (dist_triangle_right ..).trans (add_le_add hk' hx)⟩

theorem inside_of_no_return (h : ¬ Return y r (L/2) u) (hd : dist y x < L/2)
    (hq : dist q y ≤ r) : Inside x y q L u := by
  have hr : 0 ≤ r := dist_nonneg.trans hq
  have hn (p : Site) (hp : p = y ∨ p = q) : dist p y ≤ r := by
    rcases hp with rfl | rfl
    · rwa [dist_self]
    · exact hq
  intro i j k hij hjk hi hk
  have he : dist (site u j) y < L/2 :=
    lt_of_not_ge fun hu => h ⟨i,j,k,hij,hjk,hn _ hi,hu,hn _ hk⟩
  exact (dist_triangle _ y x).trans_lt ((add_lt_add he hd).trans_eq (add_halves L))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

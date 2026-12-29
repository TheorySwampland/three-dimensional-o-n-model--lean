module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Region.Chain
import Mathlib.Tactic.Linarith

/-! The contracted protection shells form a forest on every finite
subdiagram. A branch's direct parent is the smallest containing shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Forest

open QFTInfra.Foundation

variable {s : Shape} {A B : ℝ} {x : Data s} {D : Finset (Branch s)}

/-- The optional parent is absent for a root. A present parent is in the
chosen subdiagram, and no intervening branch belongs to that subdiagram. -/
def IsParent (A B : ℝ) (x : Data s) (D : Finset (Branch s))
    (p : Option (Branch s)) (j : Branch s) : Prop :=
  match p with
  | none => ∀ i ∈ D, ¬ BranchInside A B x j i
  | some i => i ∈ D ∧ BranchInside A B x j i ∧
      ∀ k ∈ D, BranchInside A B x j k → ¬ BranchInside A B x k i

def children (A B : ℝ) (x : Data s) (D : Finset (Branch s))
    (p : Option (Branch s)) : Finset (Branch s) := by
  classical
  exact D.filter (IsParent A B x D p)

def roots (A B : ℝ) (x : Data s) (D : Finset (Branch s)) : Finset (Branch s) :=
  children A B x D none

def subtree (A B : ℝ) (x : Data s) (D : Finset (Branch s)) (i : Branch s) : Finset (Branch s) := by
  classical
  exact D.filter fun j => j = i ∨ BranchInside A B x j i

@[simp] theorem mem_children {p : Option (Branch s)} {j : Branch s} :
    j ∈ children A B x D p ↔ j ∈ D ∧ IsParent A B x D p j := by
  classical
  exact Finset.mem_filter

@[simp] theorem mem_subtree {i j : Branch s} :
    j ∈ subtree A B x D i ↔ j ∈ D ∧ (j = i ∨ BranchInside A B x j i) := by
  classical
  exact Finset.mem_filter

theorem inside_outer_lt (hA : 1 < A) (hB : A^2 < B) {i j : Branch s}
    (h : BranchInside A B x i j) : outer A B x i < outer A B x j := by
  have hd : 0 ≤ radius (center x (first i)-center x (first j)) := Real.sqrt_nonneg _
  unfold BranchInside at h
  linarith [(cover_radii hA hB x j).2]

theorem inside_ne (hA : 1 < A) (hB : A^2 < B) {i j : Branch s}
    (h : BranchInside A B x i j) : i ≠ j :=
  fun he => (inside_outer_lt hA hB h).ne (congrArg (outer A B x) he)

/-- All containing branches of one branch are linearly ordered by inclusion. -/
theorem containing_comparable (h : Valid A B x) (hA : 1 < A) (hB : A^2 < B)
    {i j k : Branch s} (hi : BranchInside A B x j i) (hk : BranchInside A B x j k) :
    i = k ∨ BranchInside A B x i k ∨ BranchInside A B x k i := by
  by_cases he : i = k
  · exact Or.inl he
  refine Or.inr ?_
  rcases h.separated_cover hA hB he with hext | hki | hik
  · have ht := radius_triangle (center x (first i)) (center x (first j)) (center x (first k))
    rw [radius_distance_comm (center x (first i)) (center x (first j))] at ht
    unfold BranchInside at hi hk
    have hu := cover_radii hA hB x j
    exfalso
    linarith [hu.1, hu.2, (cover_radii hA hB x i).2, (cover_radii hA hB x k).2]
  · exact Or.inr hki
  · exact Or.inl hik

theorem parent_unique (h : Valid A B x) (hA : 1 < A) (hB : A^2 < B)
    {j : Branch s} {p q : Option (Branch s)}
    (hp : IsParent A B x D p j) (hq : IsParent A B x D q j) : p = q := by
  cases p with
  | none =>
    cases q with
    | none => rfl
    | some k => exact (hp k hq.1 hq.2.1).elim
  | some i =>
    cases q with
    | none => exact (hq i hp.1 hp.2.1).elim
    | some k =>
      rcases containing_comparable h hA hB hp.2.1 hq.2.1 with he | hik | hki
      · exact congrArg some he
      · exact (hq.2.2 i hp.1 hp.2.1 hik).elim
      · exact (hp.2.2 k hq.1 hq.2.1 hki).elim

theorem exists_parent (hA : 1 < A) (hB : A^2 < B) (j : Branch s) :
    ∃ p, IsParent A B x D p j := by
  classical
  let P := D.filter (BranchInside A B x j)
  by_cases hP : P.Nonempty
  · obtain ⟨i, hi, hmin⟩ := P.exists_min_image (outer A B x) hP
    obtain ⟨hiD, hji⟩ := Finset.mem_filter.mp hi
    refine ⟨some i, hiD, hji, fun k hk hjk hki => ?_⟩
    exact (inside_outer_lt hA hB hki).not_ge (hmin k (Finset.mem_filter.mpr ⟨hk, hjk⟩))
  · exact ⟨none, fun i hi hji => hP ⟨i, Finset.mem_filter.mpr ⟨hi, hji⟩⟩⟩

theorem existsUnique_parent (h : Valid A B x) (hA : 1 < A) (hB : A^2 < B)
    {j : Branch s} (hj : j ∈ D) :
    ∃! p, j ∈ children A B x D p := by
  obtain ⟨p, hp⟩ := exists_parent (x := x) (D := D) hA hB j
  exact ⟨p, mem_children.mpr ⟨hj,hp⟩,
    fun q hq => parent_unique h hA hB (mem_children.mp hq).2 hp⟩

theorem child_inside {i j : Branch s} (hj : j ∈ children A B x D (some i)) :
    BranchInside A B x j i := (mem_children.mp hj).2.2.1

theorem children_incomparable {p : Option (Branch s)} {j k : Branch s}
    (hj : j ∈ children A B x D p) (hk : k ∈ children A B x D p) :
    ¬ BranchInside A B x j k := by
  have ⟨hjD, hjP⟩ := mem_children.mp hj
  have ⟨hkD, hkP⟩ := mem_children.mp hk
  cases p with
  | none => exact hjP k hkD
  | some i => exact fun hjk => hjP.2.2 k hkD hjk hkP.2.1

theorem sibling_separated (h : Valid A B x) (hA : 1 < A) (hB : A^2 < B)
    {p : Option (Branch s)} {j k : Branch s}
    (hj : j ∈ children A B x D p) (hk : k ∈ children A B x D p) (hjk : j ≠ k) :
    outer A B x j + outer A B x k < radius (center x (first j)-center x (first k)) :=
  (h.separated_cover hA hB hjk).resolve_right
    (not_or.mpr ⟨children_incomparable hk hj, children_incomparable hj hk⟩)

theorem sibling_margin (h : Valid A B x) (hA : 1 < A) (hB : A^2 < B)
    {p : Option (Branch s)} {j k : Branch s}
    (hj : j ∈ children A B x D p) (hk : k ∈ children A B x D p) (hjk : j ≠ k)
    {u v : ℝ} (hu : u ≤ A) (hv : v ≤ A) :
    u * size B x (last j) + v * size B x (last k) <
      radius (center x (first j)-center x (first k)) := by
  have hb : 0 < B := (sq_nonneg A).trans_lt hB
  exact (add_le_add (mul_le_mul_of_nonneg_right hu (positive hb x (last j)).le)
    (mul_le_mul_of_nonneg_right hv (positive hb x (last k)).le)).trans_lt
      (sibling_separated h hA hB hj hk hjk)

theorem child_margin (hA : 1 < A) (hB : A^2 < B) {i j : Branch s}
    (hj : j ∈ children A B x D (some i)) :
    radius (center x (first i)-center x (first j)) + A * size B x (last j) <
      size B x (first i) / A := by
  have hd : 0 ≤ radius (center x (first j)-center x (first i)) := Real.sqrt_nonneg _
  have ho : 0 ≤ outer A B x j := (cover_radii hA hB x j).1.trans (cover_radii hA hB x j).2.le
  have hi := child_inside hj
  rw [radius_distance_comm (center x (first i)) (center x (first j))]
  cases i with
  | inl i =>
    change radius (center x (first j)-center x (first (.inl i))) + outer A B x j < 0 at hi
    exact (hi.not_ge (add_nonneg hd ho)).elim
  | inr i => exact hi

theorem subtree_mono (hA : 1 < A) (hB : A^2 < B) {i j : Branch s}
    (hij : BranchInside A B x i j) :
    subtree A B x D i ⊆ subtree A B x D j := by
  intro k hk
  obtain ⟨hkD, hki⟩ := mem_subtree.mp hk
  refine mem_subtree.mpr ⟨hkD, Or.inr ?_⟩
  rcases hki with rfl | hki
  · exact hij
  · exact hki.trans hA hB hij

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Forest
end

module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube.Charge
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube.Tree

/-! The components of a finite set of points after one more pair has been joined, and the edges
of a permutation inside them, non-gaussianity/plateau/prism.md. The next point of `i` is
`nx i`, or none if the edge leaves the set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {d : V → V → ℝ} {nx : V → Option V}

/-- The component of `i` after `k` joins. -/
def part (d : V → V → ℝ) (k : ℕ) (i : V) : Finset V := univ.filter fun j => stage d k i j

theorem mem_part {k : ℕ} {i j : V} : j ∈ part d k i ↔ stage d k i j := by simp [part]

theorem self_mem_part (k : ℕ) (i : V) : i ∈ part d k i := mem_part.mpr ((stage d k).refl i)

theorem part_congr {k : ℕ} {i j : V} (h : stage d k i j) : part d k i = part d k j := by
  ext l
  rw [mem_part, mem_part]
  exact ⟨fun h' => (stage d k).trans ((stage d k).symm h) h', fun h' => (stage d k).trans h h'⟩

theorem part_disjoint {k : ℕ} {i j : V} (h : ¬ stage d k i j) :
    Disjoint (part d k i) (part d k j) :=
  disjoint_left.mpr fun _ hi hj => h ((stage d k).trans (mem_part.mp hi)
    ((stage d k).symm (mem_part.mp hj)))

theorem part_zero (i : V) : part d 0 i = {i} := by
  ext j
  rw [mem_part, mem_singleton]
  exact ⟨fun h => (stage_zero d i j h).symm, fun h => h ▸ (stage d 0).refl i⟩

theorem part_top (i : V) : part d (Fintype.card (V × V)) i = univ := by
  ext j
  exact ⟨fun _ => mem_univ j, fun _ => mem_part.mpr (stage_top d i j)⟩

/-- The class of a point after the class of `b` has been added to that of `a`. -/
def label (S : Setoid V) (a b i : V) : Quotient S :=
  if S i b then Quotient.mk S a else Quotient.mk S i

theorem stage_succ_iff (k : Fin (Fintype.card (V × V))) (i j : V) :
    stage d (k + 1) i j ↔ label (stage d k) (pairs d k).1 (pairs d k).2 i =
      label (stage d k) (pairs d k).1 (pairs d k).2 j := by
  set S := stage d k with hS
  set a := (pairs d k).1
  set b := (pairs d k).2
  have hab : stage d (k + 1) a b := .rel _ _ ⟨k, Nat.lt_succ_self _, rfl⟩
  have hle {i j : V} (h : S i j) : stage d (k + 1) i j := stage_mono d (Nat.le_succ _) h
  have hq {i j : V} (h : S i j) : label S a b i = label S a b j := by
    have h1 : S i b ↔ S j b := ⟨fun h' => S.trans (S.symm h) h', fun h' => S.trans h h'⟩
    simp only [label, h1, show Quotient.mk S i = Quotient.mk S j from Quotient.sound h]
  constructor
  · intro h
    induction h with
    | rel x y h =>
      obtain ⟨l, hl, he⟩ := h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | hl
      · exact hq (.rel _ _ ⟨l, hl, he⟩)
      · obtain rfl : l = k := Fin.ext hl
        have hx : x = a := (congrArg Prod.fst he).symm
        have hy : y = b := (congrArg Prod.snd he).symm
        rw [hx, hy, label, label, ite_eq_left (S.refl b)]
        split_ifs <;> rfl
    | refl _ => rfl
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h h' => exact h.trans h'
  · intro h
    have key (i : V) : ∃ r, Quotient.mk S r = label S a b i ∧ stage d (k + 1) i r := by
      by_cases hi : S i b
      · exact ⟨a, by rw [label, ite_eq_left hi],
          (stage d (k + 1)).trans (hle hi) ((stage d (k + 1)).symm hab)⟩
      · exact ⟨i, by rw [label, ite_eq_right hi], (stage d (k + 1)).refl i⟩
    obtain ⟨r, hr, h1⟩ := key i
    obtain ⟨s, hs, h2⟩ := key j
    have h3 : S r s := Quotient.exact (hr.trans (h.trans hs.symm))
    exact (stage d (k + 1)).trans h1 ((stage d (k + 1)).trans (hle h3) ((stage d (k + 1)).symm h2))

/-- A pair inside one component changes nothing. -/
theorem part_succ_same {k : Fin (Fintype.card (V × V))}
    (h : stage d k (pairs d k).1 (pairs d k).2) (i : V) : part d (k + 1) i = part d k i := by
  ext j
  rw [mem_part, mem_part, stage_succ_iff]
  have hq (i : V) : label (stage d k) (pairs d k).1 (pairs d k).2 i = Quotient.mk _ i := by
    rw [label]
    split_ifs with hi
    · exact Quotient.sound ((stage d k).trans h ((stage d k).symm hi))
    · rfl
  rw [hq, hq]
  exact Quotient.eq

/-- The components of the two ends of a new pair are joined. -/
theorem part_succ_join {k : Fin (Fintype.card (V × V))} {i : V}
    (hi : stage d k i (pairs d k).1 ∨ stage d k i (pairs d k).2) :
    part d (k + 1) i = part d k (pairs d k).1 ∪ part d k (pairs d k).2 := by
  set S := stage d k with hS
  set a := (pairs d k).1
  set b := (pairs d k).2
  have hl {i : V} : label S a b i = Quotient.mk S a ↔ S a i ∨ S b i := by
    rw [label]
    split_ifs with hb
    · exact ⟨fun _ => .inr (S.symm hb), fun _ => rfl⟩
    · exact ⟨fun h => .inl (S.symm (Quotient.exact h)),
        fun h => h.elim (fun h => Quotient.sound (S.symm h)) fun h => absurd (S.symm h) hb⟩
  ext j
  rw [mem_union, mem_part, mem_part, mem_part, stage_succ_iff,
    hl.mpr (hi.imp S.symm S.symm), eq_comm, hl]

/-- The other components stay. -/
theorem part_succ_other {k : Fin (Fintype.card (V × V))} {i : V}
    (ha : ¬ stage d k i (pairs d k).1) (hb : ¬ stage d k i (pairs d k).2) :
    part d (k + 1) i = part d k i := by
  set S := stage d k with hS
  ext j
  rw [mem_part, mem_part, stage_succ_iff, label, ite_eq_right hb, label]
  split_ifs with hj
  · exact ⟨fun h => absurd (Quotient.exact h) ha, fun h => absurd (S.trans h hj) hb⟩
  · exact Quotient.eq

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube
end

module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs

/-! A test on the complete spatial word, as in `growth/stop.md`.
It reads each position strictly before the first hit, without reading
the arrival's holding time or termination decision. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height

variable {I : Type*}

/-- Stop at the first vertex satisfying `hit`. Reject words which never
arrive. The test `good` is only imposed on the strict prefix. -/
def First (hit good : I → Prop) : List I → Prop
  | [] => False
  | z :: w => hit z ∨ (good z ∧ First hit good w)

variable {hit hit' good good' : I → Prop} {p w v : List I} {j : I}

@[simp] theorem first_nil : ¬ First hit good [] := by simp [First]

theorem first_cons : First hit good (j :: w) ↔ hit j ∨ (good j ∧ First hit good w) :=
  Iff.rfl

/-- Starting inside the box, or reaching it on the very last step, is
allowed. In either case no condition is imposed on the hit itself. -/
theorem first_append_iff (hp : ∀ x ∈ p, ¬hit x) :
    First hit good (p ++ w) ↔ (∀ x ∈ p, good x) ∧ First hit good w := by
  induction p with
  | nil => simp
  | cons x p ih =>
    have hx := hp x List.mem_cons_self
    have ht := ih (fun y hy => hp y (List.mem_cons_of_mem x hy))
    simp only [List.cons_append, first_cons, hx, false_or, ht, List.forall_mem_cons, and_assoc]

theorem first_iff_at (hp : ∀ x ∈ p, ¬hit x) (hj : hit j) :
    First hit good (p ++ j :: v) ↔ ∀ x ∈ p, good x := by
  simp only [first_append_iff hp, first_cons, hj, true_or, and_true]

theorem First.split (h : First hit good w) :
    ∃ (p : List I) (j : I) (v : List I), w = p ++ j :: v ∧ hit j ∧
      (∀ x ∈ p, ¬hit x) ∧ ∀ x ∈ p, good x := by
  induction w with
  | nil => exact (first_nil h).elim
  | cons x w ih =>
    by_cases hx : hit x
    · exact ⟨[], x, w, rfl, hx, by simp, by simp⟩
    obtain ⟨hg, hw⟩ := (first_cons.mp h).resolve_left hx
    obtain ⟨p, j, v, rfl, hj, hp, hq⟩ := ih hw
    exact ⟨x :: p, j, v, rfl, hj, List.forall_mem_cons.mpr ⟨hx, hp⟩,
      List.forall_mem_cons.mpr ⟨hg, hq⟩⟩

theorem First.hit_mem (h : First hit good w) : ∃ j ∈ w, hit j := by
  obtain ⟨p, j, v, rfl, hj, _, _⟩ := h.split
  exact ⟨j, by simp, hj⟩

theorem first_of_forall (hj : j ∈ w) (hh : hit j) (hg : ∀ x ∈ w, good x) :
    First hit good w := by
  induction w with
  | nil => simp at hj
  | cons x w ih =>
    rcases List.mem_cons.mp hj with rfl | h
    · exact first_cons.mpr (.inl hh)
    · obtain ⟨hx, hw⟩ := List.forall_mem_cons.mp hg
      exact first_cons.mpr (.inr ⟨hx, ih h hw⟩)

theorem First.weaken (h : First hit good w) (hh : ∀ z, hit z → hit' z)
    (hg : ∀ z, good z → good' z) : First hit' good' w := by
  induction w with
  | nil => exact (first_nil h).elim
  | cons x w ih =>
    exact first_cons.mpr ((first_cons.mp h).imp (hh x) fun ht => ⟨hg x ht.1, ih ht.2⟩)

/-- Enlarging the box can only shorten the tested prefix. Once a hit
has occurred, the suffix can be replaced by any continuation. -/
theorem first_suffix_iff (hh : ∃ z ∈ p, hit z) :
    First hit good (p ++ w) ↔ First hit good p := by
  induction p with
  | nil => simp at hh
  | cons x p ih =>
    by_cases hx : hit x
    · simp only [List.cons_append, first_cons, hx, true_or]
    obtain ⟨j, hj, ht⟩ := hh
    have hjp := (List.mem_cons.mp hj).resolve_left (fun e => hx (e ▸ ht))
    simp only [List.cons_append, first_cons, ih ⟨j, hjp, ht⟩]

/-- The first hit in a descendant box cannot precede the first hit
of an ancestor. -/
theorem first_drop_ancestor {A : I → Prop} (hp : ∀ z ∈ p, ¬A z)
    (hh : ∀ z, hit z → A z) (hg : ∀ z, ¬A z → good z) :
    First hit good (p ++ w) ↔ First hit good w := by
  rw [first_append_iff (fun z hz hz' => hp z hz (hh z hz'))]
  exact and_iff_right (fun z hz => hg z (hp z hz))

theorem measurableSet_first {Ω : Type*} [MeasurableSpace Ω] (hit : I → Prop)
    {P : Ω → I → Prop} (hP : ∀ z, MeasurableSet {ω | P ω z}) (w : List I) :
    MeasurableSet {ω | First hit (P ω) w} := by
  induction w with
  | nil => simp
  | cons x w ih =>
    by_cases hx : hit x
    · simp [First, hx]
    · simp only [First, hx, false_or, Set.ofPred_and]
      exact (hP x).inter ih

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height

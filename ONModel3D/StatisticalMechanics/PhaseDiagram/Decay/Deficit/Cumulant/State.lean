module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Definition
public import Mathlib.Data.Finset.Option

/-! The combinatorial states of the layerwise merging, section 三 of
research/phase-diagram/work/deficit-merge.md. The labels are `Option ι`, where `none` is the
fixed insertion. A close pair ends its block, merges or splits it, and after the close pairs of a
layer the free labels are updated. All orders of the close pairs are allowed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant

open Finset

variable {ι : Type} [DecidableEq ι]

/-- The product of a direction and a site. -/
def dot (a y : Site) : ℤ := ∑ c, a c * y c

/-- Two sites of distance at most `w` in the maximum norm. -/
def Near (w : ℝ) (y z : Site) : Prop := ∀ c, |((y c - z c : ℤ) : ℝ)| ≤ w

/-- The rules of the merging: the positions of the labels, the pairs which may merge, the distance
of a close pair in every layer, and the labels of a block which are updated in a layer. -/
structure Frame (ι : Type) where
  point : ι → Site
  rel : ι → ι → Prop
  near : ℕ → ℝ
  free : ℕ → Finset (Option ι) → ι → Prop

/-- The active blocks, the layer of the last update of every label, and the number of the
recorded edges of every layer. -/
@[ext] structure State (ι : Type) where
  blocks : Finset (Finset (Option ι))
  time : ι → ℕ
  edge : ℕ → ℕ

/-- One more edge in the layer `j`. -/
def record (e : ℕ → ℕ) (j : ℕ) : ℕ → ℕ := Function.update e j (e j + 1)

namespace State

/-- The other labels of a block. -/
def rest (C : Finset (Option ι)) (f g : ι) : Finset (Option ι) := (C.erase (some f)).erase (some g)

/-- The block `C` ends. -/
def last (s : State ι) (j : ℕ) (C : Finset (Option ι)) : State ι :=
  ⟨s.blocks.erase C, s.time, record s.edge j⟩

/-- The label `f` leaves the block `C`. -/
def merge (s : State ι) (j : ℕ) (C : Finset (Option ι)) (f : ι) : State ι :=
  ⟨insert (C.erase (some f)) (s.blocks.erase C), s.time, record s.edge j⟩

/-- The block `C` splits into `U` with `f` and the remaining labels with `g`. -/
def split (s : State ι) (j : ℕ) (C : Finset (Option ι)) (f g : ι) (U : Finset (Option ι)) :
    State ι :=
  ⟨insert (insert (some f) U) (insert (insert (some g) (rest C f g \ U)) (s.blocks.erase C)),
    s.time, record s.edge j⟩

/-- The proper parts of a block which split it. -/
def parts (C : Finset (Option ι)) (f g : ι) : Finset (Finset (Option ι)) :=
  ((rest C f g).powerset.erase ∅).erase (rest C f g)

/-- The label `i` is updated after the close pairs of the layer `j`. -/
def Free (K : Frame ι) (j : ℕ) (s : State ι) (i : ι) : Prop :=
  ∃ C ∈ s.blocks, some i ∈ C ∧ K.free j C i

open scoped Classical in
/-- The update of the free labels after the layer `j`. -/
def update (K : Frame ι) (j : ℕ) (s : State ι) : State ι :=
  ⟨s.blocks, fun i => if Free K j s i then j else s.time i, s.edge⟩

end State

/-- A close pair of the block `C` in the layer `j`. -/
structure Close (K : Frame ι) (j : ℕ) (s : State ι) (C : Finset (Option ι)) (f g : ι) : Prop where
  mem : C ∈ s.blocks
  left : some f ∈ C
  right : some g ∈ C
  ne : f ≠ g
  rel : K.rel f g
  near : Near (K.near j) (K.point f) (K.point g)
  time : s.time f ≤ s.time g

/-- The successors of a state at a close pair. -/
inductive Step (K : Frame ι) (j : ℕ) (s : State ι) : State ι → Prop
  | last {C : Finset (Option ι)} {f g : ι} : Close K j s C f g → State.rest C f g = ∅ →
      Step K j s (s.last j C)
  | merge {C : Finset (Option ι)} {f g : ι} : Close K j s C f g → State.rest C f g ≠ ∅ →
      Step K j s (s.merge j C f)
  | split {C : Finset (Option ι)} {f g : ι} {U : Finset (Option ι)} : Close K j s C f g →
      U ∈ State.parts C f g → Step K j s (s.split j C f g U)

/-- The states `s` after the layers up to `t` and some close pairs of the next layer, from the
state `s₀` after the layer `j₀`, with the last layer `J`. -/
inductive Reach (K : Frame ι) (j₀ J : ℕ) (s₀ : State ι) : ℕ → State ι → Prop
  | start : Reach K j₀ J s₀ j₀ s₀
  | step {t : ℕ} {s s' : State ι} : Reach K j₀ J s₀ t s → t < J → Step K (t+1) s s' →
      Reach K j₀ J s₀ t s'
  | next {t : ℕ} {s : State ι} : Reach K j₀ J s₀ t s → t < J →
      (∀ C f g, ¬ Close K (t+1) s C f g) → Reach K j₀ J s₀ (t+1) (s.update K (t+1))

/-- The start: disjoint blocks with at least two labels. -/
structure Family (D : Finset (Finset (Option ι))) : Prop where
  disjoint : (D : Set (Finset (Option ι))).PairwiseDisjoint id
  two : ∀ C ∈ D, 2 ≤ #C

/-- The state before the first layer. -/
def initial (D : Finset (Finset (Option ι))) : State ι := ⟨D, fun _ => 0, fun _ => 0⟩

/-- The weight of the branches below a state. -/
def branch (s : State ι) : ℕ := ∏ C ∈ s.blocks, (#C - 1).factorial

/-- The number of close pairs which a state still admits. -/
def order (s : State ι) : ℕ := ∑ C ∈ s.blocks, (#C - 1)

/-- The cost of the late updates and of the edges, with the ratio `M` of the layers. -/
def cost [Fintype ι] (M L ρ ε : ℝ) (J t : ℕ) (s : State ι) : ℝ :=
  M ^ (ρ * ∑ i, ((t:ℝ) - s.time i)) * ∏ j ∈ Icc 1 J, (L / M ^ j) ^ (ε * s.edge j)

theorem mem_rest {C : Finset (Option ι)} {f g : ι} {k : Option ι} :
    k ∈ State.rest C f g ↔ k ≠ some g ∧ k ≠ some f ∧ k ∈ C := by simp [State.rest]

theorem rest_subset (C : Finset (Option ι)) (f g : ι) : State.rest C f g ⊆ C :=
  (erase_subset _ _).trans (erase_subset _ _)

theorem insert_rest {C : Finset (Option ι)} {f g : ι} (hf : some f ∈ C) (hg : some g ∈ C)
    (h : f ≠ g) : insert (some f) (insert (some g) (State.rest C f g)) = C := by
  have hg' : some g ∈ C.erase (some f) := mem_erase.2 ⟨fun e => h (Option.some.inj e).symm, hg⟩
  rw [State.rest, insert_erase hg', insert_erase hf]

theorem card_rest {C : Finset (Option ι)} {f g : ι} (hf : some f ∈ C) (hg : some g ∈ C)
    (h : f ≠ g) : #(State.rest C f g) + 2 = #C := by
  have hg' : some g ∈ C.erase (some f) := mem_erase.2 ⟨fun e => h (Option.some.inj e).symm, hg⟩
  have h1 := card_erase_add_one hf
  have h2 := card_erase_add_one hg'
  rw [State.rest]; omega

theorem mem_parts {C U : Finset (Option ι)} {f g : ι} :
    U ∈ State.parts C f g ↔ U ≠ State.rest C f g ∧ U ≠ ∅ ∧ U ⊆ State.rest C f g := by
  simp [State.parts]

/-- Replacing a block by disjoint parts of it with two labels keeps a family. -/
theorem Family.replace {D : Finset (Finset (Option ι))} (h : Family D) {C : Finset (Option ι)}
    (hC : C ∈ D) {E : Finset (Finset (Option ι))} (hE : Family E) (hs : ∀ B ∈ E, B ⊆ C) :
    Family (E ∪ D.erase C) := by
  refine ⟨?_, fun B hB => ?_⟩
  · have k (A) (hA : A ∈ E) (B) (hB : B ∈ D.erase C) : Disjoint A B :=
      disjoint_of_subset_left (hs A hA)
        (h.disjoint hC (mem_erase.1 hB).2 (mem_erase.1 hB).1.symm)
    intro A hA B hB n
    rcases mem_union.1 (mem_coe.1 hA) with hA | hA <;>
      rcases mem_union.1 (mem_coe.1 hB) with hB | hB
    · exact hE.disjoint hA hB n
    · exact k A hA B hB
    · exact (k B hB A hA).symm
    · exact h.disjoint (mem_erase.1 hA).2 (mem_erase.1 hB).2 n
  · rcases mem_union.1 hB with hB | hB
    · exact hE.two B hB
    · exact h.two B (mem_erase.1 hB).2

theorem Step.family {K : Frame ι} {j : ℕ} {s s' : State ι} (h : Step K j s s')
    (hs : Family s.blocks) : Family s'.blocks := by
  cases h with
  | last c _ =>
    simpa [State.last] using hs.replace c.mem (E := ∅) ⟨by simp, by simp⟩ (by simp)
  | @merge C f g c n =>
    refine hs.replace c.mem (E := {C.erase (some f)}) ⟨by simp, fun B hB => ?_⟩ fun B hB => ?_
    · rw [mem_singleton.1 hB]
      have := card_rest c.left c.right c.ne
      have := card_erase_add_one c.left
      have := card_pos.2 (ne_empty_iff_nonempty.1 n)
      omega
    · rw [mem_singleton.1 hB]; exact erase_subset _ _
  | @split C f g U c hU =>
    obtain ⟨n, n', hU⟩ := mem_parts.1 hU
    have e : (s.split j C f g U).blocks =
        {insert (some f) U, insert (some g) (State.rest C f g \ U)} ∪ s.blocks.erase C := by
      simp [State.split, insert_union]
    have hf : some f ∉ U := fun k => (mem_rest.1 (hU k)).2.1 rfl
    have hg : some g ∉ State.rest C f g \ U := fun k => (mem_rest.1 (mem_sdiff.1 k).1).1 rfl
    have hd : Disjoint (insert (some f) U) (insert (some g) (State.rest C f g \ U)) := by
      rw [disjoint_left]
      intro k hk hk'
      rcases mem_insert.1 hk with rfl | hk <;> rcases mem_insert.1 hk' with hk' | hk'
      · exact c.ne (Option.some.inj hk')
      · exact (mem_rest.1 (mem_sdiff.1 hk').1).2.1 rfl
      · subst hk'; exact (mem_rest.1 (hU hk)).1 rfl
      · exact (mem_sdiff.1 hk').2 hk
    rw [e]
    refine hs.replace c.mem ⟨?_, fun B hB => ?_⟩ fun B hB => ?_
    · intro A hA B hB m
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hA hB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      · exact absurd rfl m
      · exact hd
      · exact hd.symm
      · exact absurd rfl m
    · rcases mem_insert.1 hB with rfl | hB
      · rw [card_insert_of_notMem hf]
        have := card_pos.2 (ne_empty_iff_nonempty.1 n'); omega
      · rw [mem_singleton.1 hB, card_insert_of_notMem hg]
        have : (State.rest C f g \ U).Nonempty := by
          rw [sdiff_nonempty]; exact fun k => n (hU.antisymm k)
        have := card_pos.2 this; omega
    · have hr := hU.trans (rest_subset C f g)
      rcases mem_insert.1 hB with rfl | hB
      · exact insert_subset c.left hr
      · rw [mem_singleton.1 hB]
        exact insert_subset c.right (sdiff_subset.trans (rest_subset C f g))

theorem Reach.family {K : Frame ι} {j₀ J t : ℕ} {s₀ s : State ι} (h : Reach K j₀ J s₀ t s)
    (hs : Family s₀.blocks) : Family s.blocks := by
  induction h with
  | start => exact hs
  | step _ _ k ih => exact k.family ih
  | next _ _ _ ih => exact ih

theorem Reach.le {K : Frame ι} {j₀ J t : ℕ} {s₀ s : State ι} (h : Reach K j₀ J s₀ t s) :
    j₀ ≤ t := by
  induction h with
  | start => exact le_rfl
  | step _ _ _ ih => exact ih
  | next _ _ _ ih => exact ih.trans (Nat.le_succ _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant
end

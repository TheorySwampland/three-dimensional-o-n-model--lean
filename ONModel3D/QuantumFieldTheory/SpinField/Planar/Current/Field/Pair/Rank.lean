module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Pin

/-! Rank a segment on an open strand from a tip chosen for the whole
strand. The same rank is obtained from either half-edge of the segment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Trace

open StatisticalMechanics.PhaseDiagram.XY.Current.Segment
open Function
open scoped Classical

variable {H : Type} (G : Diagram H)

def openPiece (c : G.Piece) := ∃ x : G.Tip, G.piece x.val = c

abbrev Strand := {c : G.Piece // openPiece G c}

variable {G}

def root (c : Strand G) := c.property.choose

theorem root_piece (c : Strand G) : G.piece (root c).val = c.val := c.property.choose_spec

variable [Fintype H] (x : G.Tip)

def occurrence (h : H) (i : ℕ) :=
  0 < i ∧ i < G.length x ∧ (G.step^[i] x.val = h ∨ G.step^[i] x.val = G.pair h)

theorem exists_occurrence {h : H} (he : G.piece h = G.piece x.val) (hp : G.pair h ≠ h) :
    ∃ i, occurrence x h i := by
  obtain ⟨i,hi,rfl|rfl⟩ := (G.piece_iff_along x h).mp he
  · exact ⟨i,by by_contra! hz; rw [Nat.eq_zero_of_le_zero hz] at hp; exact hp x.property,
      hi,.inl rfl⟩
  have hj : i+1 < G.length x := by
    by_contra hn
    have hb := (G.mate x).property
    rw [G.mate_val,show G.length x = i+1 by omega,iterate_succ_apply',G.step_apply,
      G.pair_invol] at hb
    exact hp hb.symm
  exact ⟨i+1,Nat.succ_pos _,hj,.inr (by rw [iterate_succ_apply',G.step_apply])⟩

theorem step_ne {i j : ℕ} (hi : i < G.length x) (hj : j < G.length x) (hj' : 0 < j) :
    G.step^[i] x.val ≠ G.pair (G.step^[j] x.val) := by
  intro he
  have ht := G.prefix_value G.reference x hi
  rw [he,G.reference.property.2 _ (G.interior x hj' hj),G.prefix_value _ _ hj] at ht
  cases h : G.reference.val x.val <;> simp [h] at ht

theorem unique {h : H} {i j : ℕ} (hi : occurrence x h i) (hj : occurrence x h j) : i = j := by
  rcases hi with ⟨hi',hi,he|he⟩ <;> rcases hj with ⟨hj',hj,hf|hf⟩
  · exact Pin.before_return x hi hj (he.trans hf.symm)
  · exact (step_ne x hj hi hi' (hf.trans (congrArg G.pair he.symm))).elim
  · exact (step_ne x hi hj hj' (he.trans (congrArg G.pair hf.symm))).elim
  exact Pin.before_return x hi hj (he.trans hf.symm)

def rank (h : H) := if he : ∃ i, occurrence x h i then Nat.find he else 0

theorem rank_occurrence {h : H} (he : G.piece h = G.piece x.val) (hp : G.pair h ≠ h) :
    occurrence x h (rank x h) := by
  have ht := exists_occurrence x he hp
  rw [rank,dite_eq_left ht]
  exact Nat.find_spec ht

theorem rank_eq {h : H} {i : ℕ} (hi : occurrence x h i) : rank x h = i := by
  have ht : ∃ j, occurrence x h j := ⟨i,hi⟩
  rw [rank,dite_eq_left ht]
  exact unique x (Nat.find_spec ht) hi

theorem mark_at (S : Pin G) {h : H} (he : G.piece h = G.piece x.val)
    (hp : G.pair h ≠ h) : S.stream x (rank x h) = S.mark h := by
  rcases (rank_occurrence x he hp).2.2 with h|h
  · exact congrArg _ h
  exact (congrArg _ h).trans (S.pair _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Trace
end

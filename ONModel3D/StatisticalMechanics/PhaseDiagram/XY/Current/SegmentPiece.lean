module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.SegmentReturn
public import Mathlib.Data.Fintype.EquivFin

/-! The unoriented diagram is partitioned by the two involutions together.
An open piece consists of the half-edges encountered up to the first return
and their reversals. Its two tips determine it without reference to an
orientation. This permits selecting the same segment before and after a flip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Segment.Diagram

open Function

variable {H : Type} (G : Diagram H)

def adjacent (h k : H) : Prop := G.rev h = k ∨ G.pair h = k

/-- A piece is an unoriented segment or loop. -/
def Piece := Quot G.adjacent

instance [Finite H] : Fintype G.Piece := Fintype.ofFinite (Quot G.adjacent)

def piece (h : H) : G.Piece := Quot.mk G.adjacent h

theorem piece_surjective : Surjective G.piece := Quot.mk_surjective

@[simp] theorem piece_rev (h : H) : G.piece (G.rev h) = G.piece h :=
  (Quot.sound (r := G.adjacent) (a := h) (b := G.rev h) (Or.inl rfl)).symm

@[simp] theorem piece_pair (h : H) : G.piece (G.pair h) = G.piece h :=
  (Quot.sound (r := G.adjacent) (a := h) (b := G.pair h) (Or.inr rfl)).symm

@[simp] theorem piece_step (h : H) : G.piece (G.step h) = G.piece h := by
  rw [G.step_apply,G.piece_pair,G.piece_rev]

@[simp] theorem piece_iterate (h : H) (i : ℕ) : G.piece (G.step^[i] h) = G.piece h := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply',G.piece_step,ih]

theorem constant_on_piece {X : Type*} (f : H → X) (hr : ∀ h, f (G.rev h) = f h)
    (hp : ∀ h, f (G.pair h) = f h) {h k : H} (he : G.piece h = G.piece k) : f h = f k := by
  have hs (a b : H) (hab : G.adjacent a b) : f a = f b := by
    rcases hab with rfl | rfl
    · exact (hr a).symm
    · exact (hp a).symm
  exact congrArg (Quot.lift f hs) he

theorem closed_on_piece (P : H → Prop) (hr : ∀ h, P h → P (G.rev h))
    (hp : ∀ h, P h → P (G.pair h)) {h k : H} (he : G.piece h = G.piece k) : P h ↔ P k := by
  have r (h : H) : P (G.rev h) = P h :=
    propext ⟨fun a => G.rev_invol h ▸ hr _ a,hr h⟩
  have p (h : H) : P (G.pair h) = P h :=
    propext ⟨fun a => G.pair_invol h ▸ hp _ a,hp h⟩
  exact iff_of_eq (G.constant_on_piece P r p he)

variable [Finite H]

@[simp] theorem piece_mate (x : G.Tip) : G.piece (G.mate x).val = G.piece x.val := by
  rw [G.mate_val,G.piece_iterate]

def Along (x : G.Tip) (h : H) : Prop :=
  ∃ i < G.length x, h = G.step^[i] x.val ∨ h = G.rev (G.step^[i] x.val)

theorem along_start (x : G.Tip) : G.Along x x.val :=
  ⟨0,G.length_pos x,Or.inl rfl⟩

theorem along_rev (x : G.Tip) (h : H) (ha : G.Along x h) : G.Along x (G.rev h) := by
  obtain ⟨i,hi,rfl | rfl⟩ := ha
  · exact ⟨i,hi,Or.inr rfl⟩
  · exact ⟨i,hi,Or.inl (G.rev_invol _)⟩

theorem along_pair (x : G.Tip) (h : H) (ha : G.Along x h) : G.Along x (G.pair h) := by
  by_cases he : G.pair h = h
  · rwa [he]
  obtain ⟨i,hi,rfl | rfl⟩ := ha
  · cases i with
    | zero => exact (he x.property).elim
    | succ i =>
      refine ⟨i,by omega,Or.inr ?_⟩
      rw [iterate_succ_apply',G.step_apply,G.pair_invol]
  · have hj : i + 1 < G.length x := by
      by_contra hn
      have ht := (G.mate x).property
      rw [G.mate_val,show G.length x = i+1 by omega,iterate_succ_apply',G.step_apply,
        G.pair_invol] at ht
      exact he ht.symm
    refine ⟨i+1,hj,Or.inl ?_⟩
    rw [iterate_succ_apply',G.step_apply]

theorem piece_iff_along (x : G.Tip) (h : H) :
    G.piece h = G.piece x.val ↔ G.Along x h := by
  constructor
  · intro he
    exact (G.closed_on_piece (G.Along x) (G.along_rev x) (G.along_pair x) he).mpr
      (G.along_start x)
  · rintro ⟨i,_,rfl | rfl⟩
    · exact G.piece_iterate _ _
    · rw [G.piece_rev,G.piece_iterate]

/-- Exactly two distinct tips lie in each open piece. -/
theorem tip_piece_iff (x y : G.Tip) :
    G.piece y.val = G.piece x.val ↔ y = x ∨ y = G.mate x := by
  constructor
  · intro he
    obtain ⟨i,hi,hy | hy⟩ := (G.piece_iff_along x y.val).mp he
    · have hp := y.property
      rw [hy] at hp
      have hz : i = 0 := by
        by_contra hn
        exact G.interior x (Nat.pos_of_ne_zero hn) hi hp
      rw [hz,iterate_zero_apply] at hy
      exact Or.inl (Subtype.ext hy)
    · have ht : G.step^[i+1] x.val = y.val := by
        rw [iterate_succ_apply',G.step_apply,← hy,y.property]
      have hn : i+1 = G.length x := by
        by_contra hne
        exact G.interior x (i := i+1) (by omega) (by omega) (by rw [ht,y.property])
      rw [hn,← G.mate_val] at ht
      exact Or.inr (Subtype.ext ht.symm)
  · rintro (rfl | rfl)
    · rfl
    · exact G.piece_mate _

def Joins (P Q : G.Tip → Prop) : Prop := ∃ x, P x ∧ Q (G.mate x)

theorem joins_iff (P Q : G.Tip → Prop) (hd : ∀ x, P x → ¬Q x) :
    G.Joins P Q ↔ ∃ x y, P x ∧ Q y ∧ G.piece y.val = G.piece x.val := by
  constructor
  · rintro ⟨x,hx,hy⟩
    exact ⟨x,G.mate x,hx,hy,G.piece_mate x⟩
  · rintro ⟨x,y,hx,hy,he⟩
    rcases (G.tip_piece_iff x y).mp he with rfl | rfl
    · exact (hd _ hx hy).elim
    · exact ⟨x,hx,hy⟩

/-- The chosen starting half-edge depends solely on unoriented data. -/
def select (P Q : G.Tip → Prop) (h : G.Joins P Q) : G.Tip := Classical.choose h

theorem select_spec (P Q : G.Tip → Prop) (h : G.Joins P Q) :
    P (G.select P Q h) ∧ Q (G.mate (G.select P Q h)) := Classical.choose_spec h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Segment.Diagram
end

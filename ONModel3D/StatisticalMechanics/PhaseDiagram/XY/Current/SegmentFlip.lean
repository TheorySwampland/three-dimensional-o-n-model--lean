module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.SegmentPiece

/-! Each unoriented piece may be reversed independently. The value of an
orientation at one chosen half-edge of each piece specifies it everywhere.
At the two tips of a single segment the values are opposite. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Segment.Diagram

open Function
open scoped Classical

variable {H : Type} (G : Diagram H)

def Fits (a : H → Bool) : Prop :=
  (∀ h, a (G.rev h) = !(a h)) ∧
  (∀ h, G.pair h ≠ h → a (G.pair h) = !(a h))

abbrev Orientation := {a : H → Bool // G.Fits a}

/-- Reverse all pieces selected by the mask. The pairing and the edge
labels belong to the fixed diagram and are left untouched. -/
def turn (mask : G.Piece → Bool) (a : G.Orientation) : G.Orientation := by
  refine ⟨fun h => if mask (G.piece h) then !(a.val h) else a.val h,?_,?_⟩
  · intro h
    simp only [G.piece_rev,a.property.1]
    split <;> rfl
  · intro h hh
    simp only [G.piece_pair,a.property.2 h hh]
    split <;> rfl

theorem turn_apply (mask : G.Piece → Bool) (a : G.Orientation) (h : H) :
    (G.turn mask a).val h = if mask (G.piece h) then !(a.val h) else a.val h := rfl

theorem turn_invol (mask : G.Piece → Bool) : Involutive (G.turn mask) := by
  intro a
  apply Subtype.ext
  funext h
  rw [G.turn_apply,G.turn_apply]
  split
  · exact Bool.not_not _
  · rfl

def flip (c : G.Piece) : Equiv.Perm G.Orientation :=
  (G.turn_invol (fun k => decide (k = c))).toPerm _

theorem flip_invol (c : G.Piece) : Involutive (G.flip c) :=
  G.turn_invol (fun k => decide (k = c))

theorem flip_apply (c : G.Piece) (a : G.Orientation) (h : H) :
    (G.flip c a).val h = if G.piece h = c then !(a.val h) else a.val h := by
  simp [flip,turn_apply]

theorem agree_on_piece (a b : G.Orientation) {h k : H}
    (hc : G.piece h = G.piece k) : a.val h = b.val h ↔ a.val k = b.val k := by
  refine G.closed_on_piece (fun x => a.val x = b.val x) ?_ ?_ hc
  · intro x hx
    exact (a.property.1 x).trans ((congrArg Bool.not hx).trans (b.property.1 x).symm)
  · intro x hx
    by_cases he : G.pair x = x
    · rw [he]
      exact hx
    · exact (a.property.2 x he).trans ((congrArg Bool.not hx).trans (b.property.2 x he).symm)

/-- Arbitrary prescribed values at one representative of each piece can
be realized by reversing pieces of any one compatible orientation. -/
def valuesEquiv (r : G.Piece → H) (hr : ∀ c, G.piece (r c) = c) (z : G.Orientation) :
    G.Orientation ≃ (G.Piece → Bool) :=
  Equiv.ofBijective (fun a c => a.val (r c)) (by
    constructor
    · intro a b h
      apply Subtype.ext
      funext k
      exact (G.agree_on_piece a b (hr (G.piece k))).mp (congrFun h (G.piece k))
    · intro b
      refine ⟨G.turn (fun c => Bool.xor (b c) (z.val (r c))) z,?_⟩
      funext c
      dsimp only
      rw [G.turn_apply,hr]
      cases b c <;> cases z.val (r c) <;> rfl)

theorem step_value (a : G.Orientation) (h : H) (hh : G.pair (G.step h) ≠ G.step h) :
    a.val (G.step h) = a.val h := by
  have he : G.pair (G.rev h) ≠ G.rev h := fun e => hh (congrArg G.pair e)
  rw [G.step_apply,a.property.2 _ he,a.property.1,Bool.not_not]

variable [Finite H]

theorem prefix_value (a : G.Orientation) (x : G.Tip) {i : ℕ} (hi : i < G.length x) :
    a.val (G.step^[i] x.val) = a.val x.val := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hp := G.interior x (Nat.succ_pos i) hi
    rw [iterate_succ_apply'] at hp ⊢
    rw [G.step_value a _ hp,ih (by omega)]

theorem mate_value (a : G.Orientation) (x : G.Tip) :
    a.val (G.mate x).val = !(a.val x.val) := by
  have hp := G.length_pos x
  have he : (G.mate x).val = G.rev (G.step^[G.length x - 1] x.val) := by
    apply G.pair.injective
    rw [(G.mate x).property,← G.step_apply,
      ← iterate_succ_apply' G.step (G.length x - 1) x.val,
      show (G.length x - 1).succ = G.length x by omega,G.mate_val]
  rw [he,a.property.1,G.prefix_value a x (by omega)]

theorem flip_segment (a : G.Orientation) (x : G.Tip) (h : H) :
    (G.flip (G.piece x.val) a).val h = if G.Along x h then !(a.val h) else a.val h := by
  simp only [G.flip_apply,G.piece_iff_along]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Segment.Diagram
end

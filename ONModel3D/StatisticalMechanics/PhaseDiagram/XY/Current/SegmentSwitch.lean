module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.SegmentCharge

/-! Reversing a connection between two marks leaves every other exposed
half-edge unchanged. Thus any fixed exterior condition can be retained
while comparing the balanced sector with the two possible dipole sectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Segment.Diagram

open scoped Classical

variable {H : Type} (G : Diagram H) (P Q : G.Tip → Prop)

section Selected

variable [Finite H]

def selectedPiece (h : G.Joins P Q) : G.Piece := G.piece (G.select P Q h).val

theorem selected_tip_iff (h : G.Joins P Q) (z : G.Tip) :
    G.piece z.val = G.selectedPiece P Q h ↔
      z = G.select P Q h ∨ z = G.mate (G.select P Q h) :=
  G.tip_piece_iff _ _

theorem selected_tip_mem (h : G.Joins P Q) (z : G.Tip)
    (hz : G.piece z.val = G.selectedPiece P Q h) : P z ∨ Q z := by
  rcases (G.selected_tip_iff P Q h z).mp hz with rfl | rfl
  · exact Or.inl (G.select_spec P Q h).1
  · exact Or.inr (G.select_spec P Q h).2

theorem selected_flip_off (h : G.Joins P Q) (a : G.Orientation) (z : G.Tip)
    (hp : ¬P z) (hq : ¬Q z) :
    (G.flip (G.selectedPiece P Q h) a).val z.val = a.val z.val := by
  have hn : G.piece z.val ≠ G.selectedPiece P Q h :=
    fun hz => (G.selected_tip_mem P Q h z hz).elim hp hq
  rw [G.flip_apply,ite_eq_right hn]

end Selected

variable [Fintype H]

def twoSector (E : G.Orientation → Prop) (q : ℤ) : Finset G.Orientation :=
  Finset.univ.filter fun a => E a ∧ G.charge P a = q ∧ G.charge Q a = -q

theorem mem_twoSector {E : G.Orientation → Prop} {q : ℤ} {a : G.Orientation} :
    a ∈ G.twoSector P Q E q ↔ E a ∧ G.charge P a = q ∧ G.charge Q a = -q := by
  simp [twoSector]

theorem twoSector_le (hd : ∀ x, P x → ¬Q x) (h : G.Joins P Q)
    (E : G.Orientation → Prop)
    (he : ∀ a b : G.Orientation,
      (∀ z : G.Tip, ¬P z → ¬Q z → b.val z.val = a.val z.val) → E a → E b) :
    (G.twoSector P Q E 0).card ≤ (G.twoSector P Q E 2).card + (G.twoSector P Q E (-2)).card := by
  let e := G.flip (G.selectedPiece P Q h)
  refine le_trans (Finset.card_le_card_of_injOn e ?_ e.injective.injOn)
    (Finset.card_union_le _ _)
  intro a ha
  obtain ⟨hea,hp,hq⟩ := (G.mem_twoSector P Q).mp ha
  have heb : E (e a) := he a _ (G.selected_flip_off P Q h a) hea
  obtain ⟨hs,hp',hq'⟩ := G.selected_charge P Q hd h a
  change G.charge P (e a) = _ at hp'
  change G.charge Q (e a) = _ at hq'
  apply Finset.mem_union.mpr
  rcases hs with hs | hs
  · exact Or.inr ((G.mem_twoSector P Q).mpr ⟨heb,by omega,by omega⟩)
  · exact Or.inl ((G.mem_twoSector P Q).mpr ⟨heb,by omega,by omega⟩)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Segment.Diagram
end

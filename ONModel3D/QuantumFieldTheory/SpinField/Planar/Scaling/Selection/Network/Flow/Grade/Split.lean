module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Piece
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Disjoint

/-! All components of a diagram except at most two bins are inherited by the two open pieces. This also applies to the joined diagram after a mark is dropped. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Finset
open scoped Classical

variable {B : ℝ} {q : Sphere} {x : Item} {z : Bin} {w : Family}

theorem sift_item {Y : Type} {S : Set (Y × Item)} {y : Y} {i : Fin w.1}
    (h : (y,w.2 i) ∈ S) : ∃ j, (sift S y w).2 j = w.2 i := by
  let t := univ.filter fun a => (y,w.2 a) ∈ S
  have hi : i ∈ t := mem_filter.mpr ⟨mem_univ _,h⟩
  have he : univ.image (pick t) = t := t.image_orderEmbOfFin_univ rfl
  obtain ⟨j,_,hj⟩ := mem_image.mp (show i ∈ univ.image (pick t) from he.symm ▸ hi)
  exact ⟨j,congrArg w.2 hj⟩

theorem part_mem {Y : Type} {S : Set (Y × Item)} {y : Y} {i : Fin w.1}
    (f : Y → Item → Item) (h : (y,w.2 i) ∈ S) (hz : z ∈ band B (f y (w.2 i))) :
    z ∈ bins B (each f y (sift S y w)) := by
  obtain ⟨j,hj⟩ := sift_item h
  exact mem_bins.mpr ⟨j,by change z ∈ band B (f y ((sift S y w).2 j)); rwa [hj]⟩

theorem part (hB : 1 < B) (hz : z ∈ band B x) (hl : z ∉ loss B q) :
    ((q,x) ∈ lowSet ∧ z ∈ band B (lowItem B q x)) ∨
      ((q,x) ∈ highSet B ∧ z ∈ band B (highItem B (one_pos.trans hB) q x)) := by
  by_cases he : x.center = q.1
  · rcases x with a|⟨v,r,n⟩
    · have hh := (mem_band.mp hz).2
      exact (hh.2.not_ge hh.1).elim
    change v = q.1 at he
    subst v
    exact concentric hB hz hl
  exact off_center hB he hz

theorem covered (hB : 1 < B) (q : Sphere) (w : Family) :
    bins B w ⊆ bins B (unmark B (one_pos.trans hB) q w) ∪ loss B q := by
  intro z hz
  by_cases hl : z ∈ loss B q
  · exact mem_union_right _ hl
  refine mem_union_left _ ?_
  rw [unmark,bins_join]
  obtain ⟨i,hi⟩ := mem_bins.mp hz
  rcases part hB hi hl with ⟨h,hz⟩|⟨h,hz⟩
  · exact mem_union_left _ (part_mem (lowItem B) h hz)
  exact mem_union_right _ (part_mem (highItem B _) h hz)

theorem drop_le (hB : 1 < B) (q : Sphere) (w : Family) :
    amount B w ≤ amount B (unmark B (one_pos.trans hB) q w) + 2 :=
  (card_le_card (covered hB q w)).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left (card_loss B q) _))

theorem split_le (hB : 1 < B) (q : Sphere) (w : Family) :
    amount B w ≤ amount B (innerPart B q w) +
      amount B (outerPart B (one_pos.trans hB) q w) + 2 := by
  have h := drop_le hB q w
  rw [unmark,amount,amount,bins_join] at h
  exact h.trans (Nat.add_le_add_right (card_union_le _ _) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end

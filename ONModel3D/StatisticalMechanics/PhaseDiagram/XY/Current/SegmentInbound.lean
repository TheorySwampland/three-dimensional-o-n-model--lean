module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.SegmentPair

/-! Read the first incoming bit at any occupied address. On opposite ends
the bits are opposite. On partners the corresponding condition says
precisely that the retained site pairings fit the given tapes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Segment

open Label

variable {Λ T : Finset Site} {hT : T ⊆ Λ}

def firstBit (t : BondTape) (k : ℕ) : Bool :=
  if h : k < t.1 then (t.2 ⟨k,h⟩).1 else false

theorem firstBit_fin (t : BondTape) (j : Fin t.1) : firstBit t j.val = (t.2 j).1 := by
  rw [firstBit,dite_eq_left j.isLt]

def incoming (u : BoxTape Λ) (p : BoxHalf (size u)) : Bool :=
  Label.orientation p.val.2.1.2 (firstBit (u (bond p)) p.val.2.2)

theorem incoming_endpoint (u : BoxTape Λ) (e : ↥(incidentBonds Λ)) (j : Fin (u e).1)
    (b : Bool) :
    incoming u (endpoint (size u) e j b) = Label.orientation b ((u e).2 j).1 := by
  have he : bond (endpoint (size u) e j b) = e := Subtype.ext (copyAddress_bond _ _ _)
  rw [incoming,he]
  exact congrArg (Label.orientation b) (firstBit_fin (u e) j)

theorem incoming_point (u : BoxTape Λ) (x : ↥Λ) (j : HalfEdge (lengths (boxSiteTape x u))) :
    incoming u (point (size u) x j) = inbound (boxSiteTape x u) j := by
  erw [point_endpoint,incoming_endpoint]
  rfl

theorem incoming_reverse (u : BoxTape Λ) (p : BoxHalf (size u)) :
    incoming u (reverseHalf p) = !(incoming u p) := by
  have he : bond (reverseHalf p) = bond p := Subtype.ext (sideBond_other _ _)
  rw [incoming,incoming,he]
  change Label.orientation (!p.val.2.1.2) (firstBit (u (bond p)) p.val.2.2) = _
  cases p.val.2.1.2 <;> simp [Label.orientation]

variable {u : BoxTape Λ} {w : ↥T → SitePair} (hs : Matches hT (size u) w)

theorem pair_point (z : ↥T)
    (q : Pairing (HalfEdge (siteSize (size u) ⟨z.val,hT z.property⟩)))
    (he : (⟨_,q⟩ : SitePair) = w z) (j : HalfEdge (siteSize (size u) ⟨z.val,hT z.property⟩)) :
    (boxDiagram hs).pair (point (size u) ⟨z.val,hT z.property⟩ j) =
      point (size u) ⟨z.val,hT z.property⟩ (q.val j) := by
  apply Subtype.ext
  change partialPair w (z.val,indexOf j) = (z.val,indexOf (q.val j))
  rw [partialPair_at,← he]
  exact congrArg (Prod.mk z.val) (pairIndex_indexOf ⟨_,q⟩ j)

private theorem typed_pair (w : SitePair) {n : Side → ℕ} (he : w.1 = n) :
    ∃ q : Pairing (HalfEdge n), (⟨n,q⟩ : SitePair) = w := by
  subst n
  exact ⟨w.2,rfl⟩

theorem boxFits_iff_incoming :
    BoxFits hT u w ↔ ∀ p : BoxHalf (size u), (boxDiagram hs).pair p ≠ p →
      incoming u ((boxDiagram hs).pair p) = !(incoming u p) := by
  constructor
  · intro hw p hp
    have ht : p.val.1 ∈ T := by
      by_contra hn
      exact hp ((boxDiagram_tip hs p).mpr hn)
    let z : ↥T := ⟨p.val.1,ht⟩
    obtain ⟨j,hj⟩ := exists_point ⟨z.val,hT z.property⟩ p rfl
    obtain ⟨q,hq,he⟩ := hw z
    erw [← hj,pair_point hs z q he,incoming_point,incoming_point]
    exact hq j
  · intro h z
    obtain ⟨q,he⟩ := typed_pair (w z) (hs z)
    refine ⟨q,?_,he⟩
    intro j
    let p := point (size u) ⟨z.val,hT z.property⟩ j
    have hn : (boxDiagram hs).pair p ≠ p :=
      fun e => (boxDiagram_tip hs p).mp e z.property
    have ha := h p hn
    unfold p at ha
    erw [pair_point hs z q he,incoming_point,incoming_point] at ha
    exact ha

def boxOrientation (hw : BoxFits hT u w) : (boxDiagram hs).Orientation :=
  ⟨incoming u,incoming_reverse u,(boxFits_iff_incoming hs).mp hw⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Segment
end

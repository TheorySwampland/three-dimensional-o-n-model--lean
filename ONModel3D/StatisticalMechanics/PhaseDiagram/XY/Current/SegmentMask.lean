module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.SegmentPair

/-! A piece of the open diagram selects a set of permanent copy numbers.
Either end of a bond gives the same test. In particular the mask is
constant on retained pairs, and a piece joining two interior marks
cannot contain a crossing edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Segment

open Label
open scoped Classical

variable {Λ T : Finset Site} {hT : T ⊆ Λ} {n : BoxShape Λ} {w : ↥T → SitePair}
  (hs : Matches hT n w) (c : (boxDiagram hs).Piece)

def pieceMask : BoxMask Λ := fun e k =>
  if hk : k < n e then decide ((boxDiagram hs).piece (endpoint n e ⟨k,hk⟩ true) = c) else false

theorem pieceMask_endpoint (e : ↥(incidentBonds Λ)) (j : Fin (n e)) (b : Bool) :
    pieceMask hs c e j.val = true ↔ (boxDiagram hs).piece (endpoint n e j b) = c := by
  rw [pieceMask,dite_eq_left j.isLt,decide_eq_true_iff]
  cases b
  · have he := (boxDiagram hs).piece_rev (endpoint n e j true)
    change (boxDiagram hs).piece (reverseHalf (endpoint n e j true)) = _ at he
    rw [reverseHalf_endpoint] at he
    exact iff_of_eq (congrArg (· = c) he.symm)
  · exact Iff.rfl

theorem pieceMask_half (p : BoxHalf n) :
    pieceMask hs c (bond p) p.val.2.2 = true ↔ (boxDiagram hs).piece p = c := by
  let j : Fin (n (bond p)) := ⟨p.val.2.2,index_lt p⟩
  have he : endpoint n (bond p) j p.val.2.1.2 = p := Subtype.ext (copyAddress_eta p.val)
  exact (pieceMask_endpoint hs c (bond p) j p.val.2.1.2).trans (by rw [he])

theorem pieceMask_point (x : ↥Λ) (j : HalfEdge (siteSize n x)) :
    siteMask (pieceMask hs c) x j = true ↔ (boxDiagram hs).piece (point n x j) = c :=
  pieceMask_half hs c (point n x j)

theorem pieceMask_retained (z : ↥T) (j : HalfEdge (w z).1) :
    siteMask (pieceMask hs c) ⟨z.val,hT z.property⟩ j = true ↔
      (boxDiagram hs).piece (retainedPoint hs z j) = c :=
  pieceMask_half hs c (retainedPoint hs z j)

theorem pieceMask_closed : ClosedOn hT (pieceMask hs c) w := by
  intro z j
  have he : (boxDiagram hs).pair (retainedPoint hs z j) = retainedPoint hs z ((w z).2.val j) :=
    pairHalf_retained hs z j
  rw [Bool.eq_iff_iff,pieceMask_retained,pieceMask_retained,← he,(boxDiagram hs).piece_pair]

variable {x y : ↥Λ} (hj : (boxDiagram hs).Joins (atSite hs x) (atSite hs y))

def chosen := (boxDiagram hs).selectedPiece (atSite hs x) (atSite hs y) hj

theorem chosen_inside (p : BoxHalf n) (hp : (boxDiagram hs).piece p = chosen hs hj) :
    p.val.1 ∈ Λ := by
  by_contra hn
  let z : (boxDiagram hs).Tip :=
    ⟨p,(boxDiagram_tip hs p).mpr (fun ht => hn (hT ht))⟩
  rcases (boxDiagram hs).selected_tip_mem (atSite hs x) (atSite hs y) hj z hp with he | he
  · exact hn ((show p.val.1 = x.val from he).symm ▸ x.property)
  · exact hn ((show p.val.1 = y.val from he).symm ▸ y.property)

theorem chosen_internal : InternalMask (pieceMask hs (chosen hs hj)) := by
  intro e he k
  apply Bool.eq_false_iff.mpr
  intro hk
  by_cases hv : k < n e
  · have hi (b : Bool) := chosen_inside hs hj (endpoint n e ⟨k,hv⟩ b)
      ((pieceMask_endpoint hs _ e ⟨k,hv⟩ b).mp hk)
    exact he ⟨hi true,hi false⟩
  · rw [pieceMask,dite_eq_right hv] at hk
    contradiction

/-- A total mask rule. Nonconnecting data select no copies. -/
def mask (hT : T ⊆ Λ) (x y : ↥Λ) (n : BoxShape Λ) (w : ↥T → SitePair) : BoxMask Λ :=
  if h : connects hT x y n w then
    pieceMask (Classical.choose h) (chosen (Classical.choose h) (Classical.choose_spec h))
  else fun _ _ => false

theorem mask_eq : mask hT x y n w = pieceMask hs (chosen hs hj) := by
  rw [mask,dite_eq_left (show connects hT x y n w from ⟨hs,hj⟩)]

theorem mask_switchBox (hT : T ⊆ Λ) (x y : ↥Λ) (M : BoxMask Λ) (u : BoxTape Λ)
    (w : ↥T → SitePair) :
    mask hT x y (size (switchBox M u)) w = mask hT x y (size u) w := rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Segment
end

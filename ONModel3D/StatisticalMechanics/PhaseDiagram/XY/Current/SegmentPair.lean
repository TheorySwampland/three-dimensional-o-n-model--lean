module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.SegmentBox
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.DivergenceDecorated

/-! The pairing permutation acts only at the retained vertices. Its
definition uses the bond lengths and the unoriented local pairing records,
without any of the directions of the two currents. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Segment

open Label Function

variable {Λ T : Finset Site}

def Matches (hT : T ⊆ Λ) (n : BoxShape Λ) (w : ↥T → SitePair) : Prop :=
  ∀ z : ↥T, (w z).1 = siteSize n ⟨z.val,hT z.property⟩

theorem matches_of_fits {hT : T ⊆ Λ} {u : BoxTape Λ} {w : ↥T → SitePair}
    (hw : BoxFits hT u w) : Matches hT (size u) w := fun z => (hw z).length

def partialPair (w : ↥T → SitePair) (p : Address) : Address :=
  (p.1,if h : p.1 ∈ T then pairIndex (w ⟨p.1,h⟩) p.2 else p.2)

theorem partialPair_at (w : ↥T → SitePair) (z : ↥T) (i : Index) :
    partialPair w (z.val,i) = (z.val,pairIndex (w z) i) := by
  simp only [partialPair,dite_eq_left z.property]

theorem partialPair_off (w : ↥T → SitePair) (p : Address) (h : p.1 ∉ T) :
    partialPair w p = p := by
  rw [partialPair,dite_eq_right h]

theorem partialPair_invol (w : ↥T → SitePair) : Involutive (partialPair w) := by
  rintro ⟨x,i⟩
  by_cases hx : x ∈ T
  · let z : ↥T := ⟨x,hx⟩
    change partialPair w (partialPair w (z.val,i)) = _
    rw [partialPair_at,partialPair_at,pairIndex_involutive]
  · rw [partialPair_off w (x,i) hx,partialPair_off w (x,i) hx]

variable {hT : T ⊆ Λ} {n : BoxShape Λ} {w : ↥T → SitePair} (hs : Matches hT n w)

def retainedPoint (z : ↥T) (j : HalfEdge (w z).1) : BoxHalf n :=
  ⟨(z.val,indexOf j),by
    refine ⟨boxSideBond ⟨z.val,hT z.property⟩ j.1,rfl,?_⟩
    change j.2.val < siteSize n ⟨z.val,hT z.property⟩ j.1
    rw [← hs z]
    exact j.2.isLt⟩

theorem retainedPoint_injective (z : ↥T) : Injective (retainedPoint hs z) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ h
  have hij : i = j := congrArg (fun p : BoxHalf n => p.val.2.1) h
  subst j
  have hkl : k = l := Fin.ext (congrArg (fun p : BoxHalf n => p.val.2.2) h)
  subst l
  rfl

theorem exists_retainedPoint (z : ↥T) (p : BoxHalf n) (hp : p.val.1 = z.val) :
    ∃ j, retainedPoint hs z j = p := by
  have hb : bond p = boxSideBond ⟨z.val,hT z.property⟩ p.val.2.1 := by
    apply Subtype.ext
    change sideBond p.val.1 p.val.2.1 = sideBond z.val p.val.2.1
    rw [hp]
  have hk : p.val.2.2 < (w z).1 p.val.2.1 := by
    rw [hs z,siteSize,← hb]
    exact index_lt p
  exact ⟨⟨p.val.2.1,⟨_,hk⟩⟩,Subtype.ext (Prod.ext hp.symm rfl)⟩

theorem partialPair_retained (z : ↥T) (j : HalfEdge (w z).1) :
    partialPair w (retainedPoint hs z j).val = (retainedPoint hs z ((w z).2.val j)).val := by
  change partialPair w (z.val,indexOf j) = (z.val,indexOf ((w z).2.val j))
  rw [partialPair_at,pairIndex_indexOf]

def pairHalf (p : BoxHalf n) : BoxHalf n :=
  ⟨partialPair w p.val,by
    by_cases h : p.val.1 ∈ T
    · let z : ↥T := ⟨p.val.1,h⟩
      obtain ⟨j,hj⟩ := exists_retainedPoint hs z p rfl
      rw [← hj,partialPair_retained]
      exact (retainedPoint hs z ((w z).2.val j)).property
    · rw [partialPair_off w _ h]
      exact p.property⟩

theorem pairHalf_invol : Involutive (pairHalf hs) :=
  fun p => Subtype.ext (partialPair_invol w p.val)

theorem pairHalf_retained (z : ↥T) (j : HalfEdge (w z).1) :
    pairHalf hs (retainedPoint hs z j) = retainedPoint hs z ((w z).2.val j) :=
  Subtype.ext (partialPair_retained hs z j)

theorem pairHalf_fixed_iff (p : BoxHalf n) : pairHalf hs p = p ↔ p.val.1 ∉ T := by
  constructor
  · intro hp ht
    let z : ↥T := ⟨p.val.1,ht⟩
    obtain ⟨j,hj⟩ := exists_retainedPoint hs z p rfl
    have he : pairHalf hs (retainedPoint hs z j) = retainedPoint hs z j := by rw [hj,hp]
    rw [pairHalf_retained] at he
    exact (w z).2.property.2 j (retainedPoint_injective hs z he)
  · exact fun hp => Subtype.ext (partialPair_off w _ hp)

def boxDiagram : Diagram (BoxHalf n) where
  rev := (reverseHalf_invol n).toPerm _
  pair := (pairHalf_invol hs).toPerm _
  rev_invol := reverseHalf_invol n
  pair_invol := pairHalf_invol hs
  rev_ne := reverseHalf_ne

theorem boxDiagram_tip (p : BoxHalf n) : (boxDiagram hs).pair p = p ↔ p.val.1 ∉ T :=
  pairHalf_fixed_iff hs p

def atSite (x : ↥Λ) (p : (boxDiagram hs).Tip) : Prop := p.val.val.1 = x.val

def connects (hT : T ⊆ Λ) (x y : ↥Λ) (n : BoxShape Λ) (w : ↥T → SitePair) : Prop :=
  ∃ h : Matches hT n w, (boxDiagram h).Joins (atSite h x) (atSite h y)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Segment
end

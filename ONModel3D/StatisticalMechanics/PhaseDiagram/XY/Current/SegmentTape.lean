module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.SegmentLayer
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.SegmentInbound

/-! Recover the two bits of every numbered copy from the incoming signs
on the folded graph. For internal copies either end gives the same bits.
For a crossing copy the opposite signs in the two layers assert that
the original directions agree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Segment

open Label Function

variable {Λ : Finset Site}

def Located (e : ↥(incidentBonds Λ)) (b : Bool) : Prop :=
  (if b then e.val.1 else target e.val) ∈ Λ

def side (e : ↥(incidentBonds Λ)) : Bool := decide (e.val.1 ∈ Λ)

theorem located_side (e : ↥(incidentBonds Λ)) : Located e (side e) := by
  by_cases h : e.val.1 ∈ Λ
  · simp [Located,side,h]
  · simpa [Located,side,h] using (mem_incident.mp e.property).resolve_left h

theorem located_both (e : ↥(incidentBonds Λ)) (b : Bool) :
    Located e b ∧ Located e (!b) ↔ e.val.1 ∈ Λ ∧ target e.val ∈ Λ := by
  cases b <;> simp [Located,and_comm]

def place (n : BoxShape Λ) (e : ↥(incidentBonds Λ)) (j : Fin (n e)) (b : Bool)
    (hb : Located e b) : InnerHalf n := ⟨endpoint n e j b,hb⟩

theorem place_surjective {n : BoxShape Λ} (p : InnerHalf n) :
    ∃ e j b hb, place n e j b hb = p := by
  obtain ⟨⟨e,j,b⟩,he⟩ := endpoint_surjective n p.val
  have h : (endpoint n e j b).val.1 ∈ Λ := by
    change endpoint n e j b = p.val at he
    rw [he]
    exact p.property
  exact ⟨e,j,b,h,Subtype.ext he⟩

theorem layerRev_internal (n : BoxShape Λ) (e : ↥(incidentBonds Λ)) (j : Fin (n e))
    (b l : Bool) (hb : Located e b) (hc : Located e (!b)) :
    layerRev (place n e j b hb,l) = (place n e j (!b) hc,l) := by
  have he : (reverseHalf (endpoint n e j b)).val.1 ∈ Λ := by
    rw [reverseHalf_endpoint]
    exact hc
  rw [layerRev_inside _ he]
  exact Prod.ext (Subtype.ext (reverseHalf_endpoint n e j b)) rfl

theorem layerRev_crossing (n : BoxShape Λ) (e : ↥(incidentBonds Λ)) (j : Fin (n e))
    (b l : Bool) (hb : Located e b) (hc : ¬Located e (!b)) :
    layerRev (place n e j b hb,l) = (place n e j b hb,!l) := by
  apply layerRev_outside
  change (reverseHalf (endpoint n e j b)).val.1 ∉ Λ
  rw [reverseHalf_endpoint]
  exact hc

def layerBit (v : Bool × Bool) (l : Bool) : Bool := if l then v.1 else !v.2

def tapeRead (n : BoxShape Λ) (a : FoldChoice n) (p : LayerHalf n) : Bool :=
  if p.2 then incoming (packTape n a) p.1.val else incoming (reverseBox (packTape n a)) p.1.val

theorem tapeRead_place (n : BoxShape Λ) (a : FoldChoice n) (e : ↥(incidentBonds Λ))
    (j : Fin (n e)) (b l : Bool) (hb : Located e b) :
    tapeRead n a (place n e j b hb,l) = Label.orientation b (layerBit (a e j) l) := by
  cases l
  · exact incoming_endpoint (reverseBox (packTape n a)) e j b
  · exact incoming_endpoint (packTape n a) e j b

def Reversed (n : BoxShape Λ) (f : LayerHalf n → Bool) : Prop :=
  ∀ p, f (layerRev p) = !(f p)

private theorem turn_side (b v : Bool) :
    Label.orientation (!b) v = !(Label.orientation b v) := by
  cases b <;> simp [Label.orientation]

private theorem turn_layer (b l : Bool) (v : Bool × Bool) (he : v.1 = v.2) :
    Label.orientation b (layerBit v (!l)) = !(Label.orientation b (layerBit v l)) := by
  cases b <;> cases l <;> simp [Label.orientation,layerBit,he]

private theorem turn_layer_converse (b : Bool) (v : Bool × Bool)
    (he : Label.orientation b (layerBit v false) = !(Label.orientation b (layerBit v true))) :
    v.1 = v.2 := by
  cases b <;> simp [Label.orientation,layerBit] at he <;> exact he.symm

theorem reversed_iff_aligned (n : BoxShape Λ) (a : FoldChoice n) :
    Reversed n (tapeRead n a) ↔ AlignedBoundary (packTape n a) := by
  constructor
  · intro h e he j
    have hc : ¬Located e (!(side e)) :=
      fun h' => he ((located_both e _).mp ⟨located_side e,h'⟩)
    have hv := h (place n e j (side e) (located_side e),true)
    erw [layerRev_crossing n e j _ _ _ hc,tapeRead_place,tapeRead_place] at hv
    exact turn_layer_converse (side e) (a e j) hv
  · rintro h ⟨p,l⟩
    obtain ⟨e,j,b,hb,rfl⟩ := place_surjective p
    by_cases hc : Located e (!b)
    · rw [layerRev_internal _ _ _ _ _ _ hc,tapeRead_place,tapeRead_place]
      exact turn_side _ _
    · have hout : ¬(e.val.1 ∈ Λ ∧ target e.val ∈ Λ) :=
        fun hi => hc ((located_both e b).mpr hi).2
      rw [layerRev_crossing _ _ _ _ _ _ hc,tapeRead_place,tapeRead_place]
      exact turn_layer _ _ _ (h e hout j)

private theorem orientation_twice (b v : Bool) :
    Label.orientation b (Label.orientation b v) = v := by cases b <;> simp [Label.orientation]

def valueAt (n : BoxShape Λ) (f : LayerHalf n → Bool) (e : ↥(incidentBonds Λ))
    (j : Fin (n e)) (l : Bool) : Bool :=
  Label.orientation (side e) (f (place n e j (side e) (located_side e),l))

theorem valueAt_place (n : BoxShape Λ) {f : LayerHalf n → Bool} (hf : Reversed n f)
    (e : ↥(incidentBonds Λ)) (j : Fin (n e)) (l b : Bool) (hb : Located e b) :
    valueAt n f e j l = Label.orientation b (f (place n e j b hb,l)) := by
  have hall (c : Bool) (hc : Located e c) :
      Label.orientation c (f (place n e j c hc,l)) =
        Label.orientation b (f (place n e j b hb,l)) := by
    by_cases he : c = b
    · subst c
      rfl
    · have hcb : c = !b := by cases c <;> cases b <;> simp_all
      subst c
      have h := hf (place n e j b hb,l)
      rw [layerRev_internal _ _ _ _ _ _ hc] at h
      rw [h]
      cases b <;> simp [Label.orientation]
  exact hall _ _

def encode (n : BoxShape Λ) (f : LayerHalf n → Bool) : FoldChoice n :=
  fun e j => (valueAt n f e j true,!(valueAt n f e j false))

theorem encode_tapeRead (n : BoxShape Λ) (a : FoldChoice n) : encode n (tapeRead n a) = a := by
  funext e j
  unfold encode valueAt
  rw [tapeRead_place,tapeRead_place,orientation_twice,orientation_twice]
  simp [layerBit]

theorem tapeRead_encode (n : BoxShape Λ) {f : LayerHalf n → Bool} (hf : Reversed n f) :
    tapeRead n (encode n f) = f := by
  have he (e : ↥(incidentBonds Λ)) (j : Fin (n e)) (l : Bool) :
      layerBit (encode n f e j) l = valueAt n f e j l := by
    cases l <;> simp [encode,layerBit]
  funext p
  rcases p with ⟨p,l⟩
  obtain ⟨e,j,b,hb,rfl⟩ := place_surjective p
  rw [tapeRead_place,he,valueAt_place n hf e j l b hb,orientation_twice]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Segment
end

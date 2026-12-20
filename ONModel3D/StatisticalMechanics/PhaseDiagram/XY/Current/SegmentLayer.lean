module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.DivergenceFold
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.SegmentSplit

/-! Fold the two layers together along the boundary of the box. The
first layer is labelled true. Along an internal copy, edge reversal
changes ends in the same layer. At a crossing copy it changes layers
at the same interior end. Pairings always stay in their own layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Segment

open Label Function
open scoped Classical

variable {Λ T : Finset Site} {hT : T ⊆ Λ}

abbrev InnerHalf (n : BoxShape Λ) := {p : BoxHalf n // p.val.1 ∈ Λ}
abbrev LayerHalf (n : BoxShape Λ) := InnerHalf n × Bool

def innerPoint (n : BoxShape Λ) (x : ↥Λ) (j : HalfEdge (siteSize n x)) : InnerHalf n :=
  ⟨point n x j,x.property⟩

variable {n : BoxShape Λ}

def layerRev (z : LayerHalf n) : LayerHalf n :=
  if h : (reverseHalf z.1.val).val.1 ∈ Λ then (⟨reverseHalf z.1.val,h⟩,z.2)
  else (z.1,!z.2)

theorem layerRev_inside (z : LayerHalf n) (h : (reverseHalf z.1.val).val.1 ∈ Λ) :
    layerRev z = (⟨reverseHalf z.1.val,h⟩,z.2) := dite_eq_left h

theorem layerRev_outside (z : LayerHalf n) (h : (reverseHalf z.1.val).val.1 ∉ Λ) :
    layerRev z = (z.1,!z.2) := dite_eq_right h

theorem layerRev_invol (n : BoxShape Λ) : Involutive (layerRev (n := n)) := by
  intro z
  by_cases h : (reverseHalf z.1.val).val.1 ∈ Λ
  · have hh : (reverseHalf (reverseHalf z.1.val)).val.1 ∈ Λ := by
      rw [reverseHalf_invol n z.1.val]
      exact z.1.property
    rw [layerRev_inside z h,layerRev_inside _ hh]
    exact Prod.ext (Subtype.ext (reverseHalf_invol n z.1.val)) rfl
  · rw [layerRev_outside z h,layerRev_outside (z.1,!z.2) h]
    exact Prod.ext rfl (Bool.not_not _)

theorem layerRev_ne (z : LayerHalf n) : layerRev z ≠ z := by
  intro he
  by_cases h : (reverseHalf z.1.val).val.1 ∈ Λ
  · rw [layerRev_inside z h] at he
    exact reverseHalf_ne _ (congrArg (fun p : LayerHalf n => p.1.val) he)
  · rw [layerRev_outside z h] at he
    have hb : (!z.2) = z.2 := congrArg Prod.snd he
    cases hp : z.2 <;> simp [hp] at hb

variable (i : FoldIndex hT)

def layerRecord (b : Bool) : ↥T → SitePair := if b then i.val.1.2 else i.val.2

theorem layer_matches (b : Bool) : Matches hT i.val.1.1 (layerRecord i b) := by
  cases b
  · exact i.property.2
  · exact i.property.1

def layerPair (z : LayerHalf i.val.1.1) : LayerHalf i.val.1.1 :=
  (⟨pairHalf (layer_matches i z.2) z.1.val,z.1.property⟩,z.2)

theorem layerPair_invol : Involutive (layerPair i) :=
  fun z => Prod.ext (Subtype.ext (pairHalf_invol (layer_matches i z.2) z.1.val)) rfl

def layerDiagram : Diagram (LayerHalf i.val.1.1) where
  rev := (layerRev_invol _).toPerm _
  pair := (layerPair_invol i).toPerm _
  rev_invol := layerRev_invol _
  pair_invol := layerPair_invol i
  rev_ne := layerRev_ne

theorem layer_tip_iff (z : LayerHalf i.val.1.1) :
    (layerDiagram i).pair z = z ↔ z.1.val.val.1 ∉ T := by
  rw [← pairHalf_fixed_iff (layer_matches i z.2) z.1.val]
  exact ⟨fun h => congrArg (fun p : LayerHalf i.val.1.1 => p.1.val) h,
    fun h => Prod.ext (Subtype.ext h) rfl⟩

def mark (b : Bool) (z : (layerDiagram i).Tip) : Prop := z.val.2 = b

abbrev Link := (layerDiagram i).Crossing (mark i true)

theorem tip_site {x : ↥Λ} (hall : ∀ z : ↥Λ, z ≠ x → z.val ∈ T) (z : (layerDiagram i).Tip) :
    z.val.1.val.val.1 = x.val := by
  have hn := (layer_tip_iff i _).mp z.property
  by_contra he
  exact hn (hall ⟨z.val.1.val.val.1,z.val.1.property⟩ (fun e => he (congrArg Subtype.val e)))

def layerTip (x : ↥Λ) (hx : x.val ∉ T) (b : Bool) (j : HalfEdge (siteSize i.val.1.1 x)) :
    (layerDiagram i).Tip :=
  ⟨(innerPoint i.val.1.1 x j,b),(layer_tip_iff i _).mpr hx⟩

def tipEquiv (x : ↥Λ) (hx : x.val ∉ T) (hall : ∀ z : ↥Λ, z ≠ x → z.val ∈ T) :
    (Bool × HalfEdge (siteSize i.val.1.1 x)) ≃ (layerDiagram i).Tip :=
  Equiv.ofBijective (fun a => layerTip i x hx a.1 a.2) (by
    constructor
    · intro a b h
      exact Prod.ext (congrArg (fun z : (layerDiagram i).Tip => z.val.2) h)
        (point_injective _ x (congrArg (fun z : (layerDiagram i).Tip => z.val.1.val) h))
    · intro z
      obtain ⟨j,hj⟩ := exists_point x z.val.1.val (tip_site i hall z)
      exact ⟨(z.val.2,j),Subtype.ext (Prod.ext (Subtype.ext hj) rfl)⟩)

private theorem charge_sum_equiv {H J : Type} [Fintype H] [Fintype J] (G : Diagram H)
    (a : G.Orientation) (P : G.Tip → Prop) (e : J ≃ G.Tip) :
    G.charge P a = ∑ j, if P (e j) then sign (a.val (e j).val) else 0 := by
  rw [Diagram.charge,Finset.sum_filter]
  exact (e.sum_comp (fun z => if P z then sign (a.val z.val) else 0)).symm

theorem charge_layer (x : ↥Λ) (hx : x.val ∉ T) (hall : ∀ z : ↥Λ, z ≠ x → z.val ∈ T)
    (a : (layerDiagram i).Orientation) (b : Bool) :
    (layerDiagram i).charge (mark i b) a =
      ∑ j, sign (a.val (innerPoint i.val.1.1 x j,b)) := by
  rw [charge_sum_equiv _ _ _ (tipEquiv i x hx hall),Fintype.sum_prod_type,Fintype.sum_bool]
  cases b <;> simp [tipEquiv,layerTip,mark]

theorem charge_second (a : (layerDiagram i).Orientation) :
    (layerDiagram i).charge (mark i false) a = -(layerDiagram i).charge (mark i true) a := by
  have he : mark i false = fun z => ¬mark i true z := by
    funext z
    exact propext Bool.eq_false_iff
  rw [he,Diagram.charge_compl]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Segment
end

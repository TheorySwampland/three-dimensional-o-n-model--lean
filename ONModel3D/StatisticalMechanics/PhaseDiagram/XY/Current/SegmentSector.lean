module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.SegmentTape

/-! Identification of the numbered two-colour sector with the orientations
of the double layer. The incoming sign convention gives first charge `-q`
for red outflow `q`. Pairings enforce zero outflow at all retained sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Segment

open Label

variable {Λ T : Finset Site} {hT : T ⊆ Λ}

theorem boxFits_iff_inner {u : BoxTape Λ} {w : ↥T → SitePair}
    (hs : Matches hT (size u) w) :
    BoxFits hT u w ↔ ∀ p : InnerHalf (size u), pairHalf hs p.val ≠ p.val →
      incoming u (pairHalf hs p.val) = !(incoming u p.val) := by
  rw [boxFits_iff_incoming hs]
  constructor
  · exact fun h p => h p.val
  · intro h p hp
    have ht : p.val.1 ∈ T := by
      by_contra hn
      exact hp ((boxDiagram_tip hs p).mpr hn)
    exact h ⟨p,hT ht⟩ hp

variable (i : FoldIndex hT)

theorem layer_fits_iff (a : FoldChoice i.val.1.1) :
    (layerDiagram i).Fits (tapeRead i.val.1.1 a) ↔
      AlignedBoundary (packTape i.val.1.1 a) ∧
      BoxFits hT (packTape i.val.1.1 a) i.val.1.2 ∧
      BoxFits hT (reverseBox (packTape i.val.1.1 a)) i.val.2 := by
  let u := packTape i.val.1.1 a
  have h₁ := boxFits_iff_inner (u := u) i.property.1
  have h₂ := boxFits_iff_inner (u := reverseBox u) i.property.2
  constructor
  · rintro ⟨hr,hp⟩
    refine ⟨(reversed_iff_aligned _ _).mp hr,h₁.mpr ?_,h₂.mpr ?_⟩
    · intro p hn
      exact hp (p,true) (fun e => hn (congrArg (fun z : LayerHalf i.val.1.1 => z.1.val) e))
    · intro p hn
      exact hp (p,false) (fun e => hn (congrArg (fun z : LayerHalf i.val.1.1 => z.1.val) e))
  · rintro ⟨ha,hb,hc⟩
    refine ⟨(reversed_iff_aligned _ _).mpr ha,?_⟩
    rintro ⟨p,b⟩ hp
    cases b
    · exact h₂.mp hc p (fun e => hp (Prod.ext (Subtype.ext e) rfl))
    · exact h₁.mp hb p (fun e => hp (Prod.ext (Subtype.ext e) rfl))

variable (x : ↥Λ) (hx : x.val ∉ T) (hall : ∀ z : ↥Λ, z ≠ x → z.val ∈ T)
  (a : FoldChoice i.val.1.1) (f : (layerDiagram i).Orientation)
  (he : f.val = tapeRead i.val.1.1 a)

include hx hall he in
theorem charge_first_read :
    (layerDiagram i).charge (mark i true) f =
      ∑ j, sign (inbound (boxSiteTape x (packTape i.val.1.1 a)) j) := by
  rw [charge_layer i x hx hall,he]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg sign (incoming_point (packTape i.val.1.1 a) x j)

include hx hall he in
theorem charge_second_read :
    (layerDiagram i).charge (mark i false) f =
      ∑ j, sign (reverseInbound (boxSiteTape x (packTape i.val.1.1 a)) j) := by
  rw [charge_layer i x hx hall,he]
  apply Finset.sum_congr rfl
  intro j _
  let u := packTape i.val.1.1 a
  exact congrArg sign ((incoming_point (reverseBox u) x j).trans (inbound_reverseBox u x j))

include hx hall he in
theorem foldAccept_iff_charge (q : ℤ) :
    FoldAccept hT i.val (Pi.single x q) 0 a ↔ (layerDiagram i).charge (mark i true) f = -q := by
  constructor
  · intro h
    rw [charge_first_read i x hx hall a f he]
    simpa only [add_zero,Pi.single_eq_same] using h.1.1 x
  · intro h
    have hf : (layerDiagram i).Fits (tapeRead i.val.1.1 a) := he ▸ f.property
    obtain ⟨ha,hb,hc⟩ := (layer_fits_iff i a).mp hf
    rw [FoldAccept,add_zero,sub_zero]
    refine ⟨⟨?_,?_,ha⟩,hb,hc⟩
    · intro z
      by_cases hz : z = x
      · subst z
        rw [Pi.single_eq_same,← charge_first_read i x hx hall a f he,h]
      · rw [Pi.single_eq_of_ne hz,neg_zero]
        exact (balanced_iff_sum_zero _).mp (hb ⟨z.val,hall z hz⟩).balanced
    · intro z
      by_cases hz : z = x
      · subst z
        rw [Pi.single_eq_same,← charge_second_read i x hx hall a f he,charge_second i,h,neg_neg]
      · let u := packTape i.val.1.1 a
        have hv : inbound (boxSiteTape z (reverseBox u)) = reverseInbound (boxSiteTape z u) :=
          funext (inbound_reverseBox u z)
        rw [Pi.single_eq_of_ne hz,← hv]
        exact (balanced_iff_sum_zero _).mp (hc ⟨z.val,hall z hz⟩).balanced

/-- An exact bijection, including the boundary, for every integer insertion. -/
def foldSectorEquiv (q : ℤ) :
    {a // FoldAccept hT i.val (Pi.single x q) 0 a} ≃
      (layerDiagram i).Sector (mark i true) (-q) where
  toFun v := by
    have hf := (layer_fits_iff i v.val).mpr ⟨v.property.1.2.2,v.property.2⟩
    let g : (layerDiagram i).Orientation := ⟨tapeRead i.val.1.1 v.val,hf⟩
    exact ⟨g,(foldAccept_iff_charge i x hx hall v.val g rfl q).mp v.property⟩
  invFun o := by
    let b := encode i.val.1.1 o.val.val
    have hb : o.val.val = tapeRead i.val.1.1 b :=
      (tapeRead_encode i.val.1.1 o.val.property.1).symm
    exact ⟨b,(foldAccept_iff_charge i x hx hall b o.val hb q).mpr o.property⟩
  left_inv v := Subtype.ext (encode_tapeRead i.val.1.1 v.val)
  right_inv o := Subtype.ext (Subtype.ext (tapeRead_encode i.val.1.1 o.val.property.1))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Segment
end

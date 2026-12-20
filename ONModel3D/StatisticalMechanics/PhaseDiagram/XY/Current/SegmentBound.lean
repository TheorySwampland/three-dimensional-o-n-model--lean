module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.SegmentInbound
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.SegmentMask
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.SegmentTrace
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.DivergenceBound

/-! The finite connection estimate for a red-blue pair of currents.
An unoriented segment between two opened sites selects exactly one
half-edge at each, with opposite incoming signs. Reversing it preserves
the retained pairing weights and maps into the two signed dipole sectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Segment

open Label MeasureTheory
open scoped InnerProductSpace

variable {Λ T : Finset Site} {β : ℝ}

theorem pieceMask_unique {hT : T ⊆ Λ} {n : BoxShape Λ} {w : ↥T → SitePair}
    (hs : Matches hT n w) (x : ↥Λ) (hx : x.val ∉ T) (z : (boxDiagram hs).Tip)
    (hz : z.val.val.1 = x.val) (hm : ((boxDiagram hs).mate z).val.val.1 ≠ x.val) :
    ∃ j : HalfEdge (siteSize n x), point n x j = z.val ∧
      ∀ i : HalfEdge (siteSize n x),
        siteMask (pieceMask hs ((boxDiagram hs).piece z.val)) x i = true ↔ i = j := by
  obtain ⟨j,hj⟩ := exists_point x z.val hz
  refine ⟨j,hj,fun i => ?_⟩
  rw [pieceMask_point]
  constructor
  · intro h
    let t : (boxDiagram hs).Tip := ⟨point n x i,(boxDiagram_tip hs _).mpr hx⟩
    rcases ((boxDiagram hs).tip_piece_iff z t).mp h with he | he
    · exact point_injective n x ((congrArg Subtype.val he).trans hj.symm)
    · exact (hm (congrArg (fun a : (boxDiagram hs).Tip => a.val.val.1) he).symm).elim
  · rintro rfl
    rw [hj]

theorem joinMask_of_connects (hT : T ⊆ Λ) {x y : ↥Λ} (hxy : x ≠ y)
    (hx : x.val ∉ T) (hy : y.val ∉ T) {u : BoxTape Λ} {w : ↥T → SitePair}
    (hw : BoxFits hT u w) (hc : connects hT x y (size u) w) :
    JoinMask hT x y u w (mask hT x y (size u) w) := by
  obtain ⟨hs,h⟩ := hc
  let G := boxDiagram hs
  let z := G.select (atSite hs x) (atSite hs y) h
  have hz : z.val.val.1 = x.val := (G.select_spec _ _ h).1
  have hm : (G.mate z).val.val.1 = y.val := (G.select_spec _ _ h).2
  have hn : x.val ≠ y.val := fun e => hxy (Subtype.ext e)
  obtain ⟨j,hj,hj'⟩ := pieceMask_unique hs x hx z hz (fun e => hn (e.symm.trans hm))
  obtain ⟨k,hk,hk'⟩ := pieceMask_unique hs y hy (G.mate z) hm
    (by rw [G.mate_invol z,hz]; exact hn)
  rw [G.piece_mate] at hk'
  rw [mask_eq hs h]
  refine ⟨chosen_internal hs h,pieceMask_closed hs _,j,k,hj',hk',?_⟩
  have ha := G.mate_value (boxOrientation hs hw) z
  change incoming u (G.mate z).val = !(incoming u z.val) at ha
  erw [← hj,← hk,incoming_point,incoming_point] at ha
  exact ha

theorem connects_le_dipole (hβ : 0 ≤ β) (hT : T ⊆ Λ) {x y : ↥Λ} (hxy : x ≠ y)
    (hx : x.val ∉ T) (hy : y.val ∉ T) (hall : ∀ z : ↥Λ, z ≠ x → z ≠ y → z.val ∈ T) :
    (decoratedLaw hβ Λ T hT).toMeasure.real {p | connects hT x y (size p.1) p.2} ≤
      2 * ((∫ σ, ⟪(σ x.val).val,(σ y.val).val⟫_ℝ ∂(plusLaw β Λ).toMeasure) *
        (∫ σ, ⟪(σ x.val).val,(σ y.val).val⟫_ℝ ∂(freeLaw β Λ).toMeasure)) :=
  decoratedLaw_le_dipole hβ hT hxy hall _ (mask hT x y)
    (fun _ _ hp hw => joinMask_of_connects hT hxy hx hy hw hp)

theorem connects_le_free (hβ : 0 ≤ β) (hT : T ⊆ Λ) {x y : ↥Λ} (hxy : x ≠ y)
    (hx : x.val ∉ T) (hy : y.val ∉ T) (hall : ∀ z : ↥Λ, z ≠ x → z ≠ y → z.val ∈ T) :
    (decoratedLaw hβ Λ T hT).toMeasure.real {p | connects hT x y (size p.1) p.2} ≤
      2 * (∫ σ, ⟪(σ x.val).val,(σ y.val).val⟫_ℝ ∂(freeLaw β Λ).toMeasure) :=
  decoratedLaw_le_free hβ hT hxy hall _ (mask hT x y)
    (fun _ _ hp hw => joinMask_of_connects hT hxy hx hy hw hp)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Segment
end

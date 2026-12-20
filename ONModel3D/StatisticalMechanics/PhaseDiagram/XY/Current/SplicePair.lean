module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.SpliceLocal
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.LabelStepFlipMask

/-! An involution on the occupied permanent addresses can be stored as
a family of local matchings. On the unchanged part we keep the old
pairing records, including their copy numbers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

namespace Splice

variable {ω : Network}

/-- Requirements on a proposed partner map. It is enough to specify its
action on the occupied addresses. -/
structure Partner (ω : Network) (P : Address → Address) : Prop where
  site : ∀ p, (P p).1 = p.1
  opposite : ∀ b p, IsAt ω b p → IsAt ω (!b) (P p)
  twice : ∀ b p, IsAt ω b p → P (P p) = p

theorem encode (s : SiteTape) (f : Index → Index)
    (hop : ∀ b j, Occupied s b j → Occupied s (!b) (f j))
    (hin : ∀ b j, Occupied s b j → f (f j) = j) :
    ∃ w : SitePair, Fits s w ∧ ∀ b j, Occupied s b j → pairIndex w j = f j := by
  have h (i : HalfEdge (lengths s)) : Occupied s (inbound s i) (indexOf i) := ⟨i,rfl,rfl⟩
  have h' (i : HalfEdge (lengths s)) := hop _ _ (h i)
  unfold Occupied at h'
  choose g hg hb using h'
  have hi (i) : g (g i) = i := by
    apply indexOf_injective
    rw [hg,hg,hin _ _ (h i)]
  have hn (i) : g i ≠ i := by
    intro he
    have e := hb i
    rw [he] at e
    cases hbit : inbound s i <;> simp [hbit] at e
  let p : Pairing (HalfEdge (lengths s)) := ⟨g,hi,hn⟩
  refine ⟨⟨lengths s,p⟩,⟨p,hb,rfl⟩,?_⟩
  rintro b j ⟨i,rfl,_⟩
  rw [pairIndex_indexOf]
  exact hg i

theorem Partner.realize {P : Address → Address} (hp : Partner ω P)
    (x : Site) :
    ∃ w : SitePair, Fits (siteTape x ω.1) w ∧
      ∀ b j, IsAt ω b (x,j) → (x,pairIndex w j) = P (x,j) := by
  let f := fun j => (P (x,j)).2
  have he (j) : (x,f j) = P (x,j) := Prod.ext (hp.site (x,j)).symm rfl
  have hop (b j) (hj : IsAt ω b (x,j)) : IsAt ω (!b) (x,f j) := by
    rw [he]
    exact hp.opposite b _ hj
  have hin (b j) (hj : IsAt ω b (x,j)) : f (f j) = j := by
    change (P (x,f j)).2 = j
    rw [he,hp.twice b _ hj]
  obtain ⟨w,hw,hw'⟩ := encode (siteTape x ω.1) f hop hin
  refine ⟨w,hw,fun b j hj => ?_⟩
  rw [hw' b j hj,he]

/-- Realise the new partner map at every site in the finite support.
The temporary network `(u,ω.2)` is used only to read orientations. -/
theorem realize (hω : Valid ω) (u : LatticeBond → BondTape) (S : Finset Site)
    (hu : ∀ e ∉ internalBonds S, u e = ω.1 e)
    (hf : ∀ x c, siteFlux (siteTape x u) c = 0)
    {P : Address → Address} (hp : Partner (u,ω.2) P)
    (hout : ∀ p : Address, p.1 ∉ S → P p = pairAddress ω.2 p) :
    ∃ w : Site → SitePair, IsReplacement ω (u,w) ∧
      ∀ b p, IsAt (u,ω.2) b p → pairAddress w p = P p := by
  have hsite (x : Site) (hx : x ∉ S) : siteTape x u = siteTape x ω.1 := by
    apply siteTape_congr
    intro e he
    apply hu
    intro hi
    obtain ⟨h₁,h₂⟩ := mem_internal.mp hi
    rcases mem_incident.mp he with h | h
    · exact hx ((Finset.mem_singleton.mp h) ▸ h₁)
    · exact hx ((Finset.mem_singleton.mp h) ▸ h₂)
  have hw (x : Site) : ∃ w : SitePair, Fits (siteTape x u) w ∧
      (∀ b j, IsAt (u,ω.2) b (x,j) → (x,pairIndex w j) = P (x,j)) ∧
      (x ∉ S → w = ω.2 x) := by
    by_cases hx : x ∈ S
    · obtain ⟨w,hv,he⟩ := hp.realize x
      exact ⟨w,hv,he,fun h => (h hx).elim⟩
    · refine ⟨ω.2 x,?_,fun _ j _ => (hout (x,j) hx).symm,fun _ => rfl⟩
      rw [hsite x hx]
      exact hω x
  choose w h₁ h₂ h₃ using hw
  exact ⟨w,⟨⟨h₁,hf⟩,S,hu,h₃⟩,fun b p h => h₂ p.1 b p.2 h⟩

end Splice

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end

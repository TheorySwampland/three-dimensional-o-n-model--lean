module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.LabelStepFlipRegion
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyCount

/-! Recovering the old local state from the new state and the old first
directions on the bonds meeting the boundary. This counts local preimages
without fixing the exterior or assuming independence of the reversal
decisions within the box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

variable {Λ U : Finset Site} {ω ν : Network} {c d : Address → Bool}

theorem bondTape_ext {u v : BondTape} (hl : u.1 = v.1)
    (h : ∀ k, k < u.1 → tapeEntry u k = tapeEntry v k) : u = v := by
  rcases u with ⟨n,s⟩
  rcases v with ⟨m,t⟩
  change n = m at hl
  subst m
  apply congrArg (Sigma.mk (β := Tape) n)
  funext j
  have he := h j.val j.isLt
  simpa only [tapeEntry,dite_eq_left j.isLt] using he

theorem tapeEntry_flipNetwork (ω : Network) (c : Address → Bool) (e : LatticeBond)
    {k : ℕ} (hk : k < (ω.1 e).1) :
    tapeEntry ((flipNetwork ω c).1 e) k =
      if flipMark ω c (referenceAt e k) then turn (tapeEntry (ω.1 e) k) else tapeEntry (ω.1 e) k :=
  tapeEntry_turnTape (fun i => flipMark ω c (referenceAt e i)) (ω.1 e) hk

private theorem tape_eq_of_flips {e : LatticeBond}
    (he : (flipNetwork ω c).1 e = (flipNetwork ν d).1 e)
    (ha : ∀ k, k < (ω.1 e).1 → (tapeEntry (ω.1 e) k).1 = (tapeEntry (ν.1 e) k).1) :
    ω.1 e = ν.1 e := by
  have hl := congrArg Sigma.fst he
  change (ω.1 e).1 = (ν.1 e).1 at hl
  refine bondTape_ext hl fun k hk => Prod.ext (ha k hk) ?_
  have hd := congrArg (fun u => (tapeEntry u k).2) he
  change (tapeEntry ((flipNetwork ω c).1 e) k).2 = (tapeEntry ((flipNetwork ν d).1 e) k).2 at hd
  rw [tapeEntry_flipNetwork ω c e hk,tapeEntry_flipNetwork ν d e (hl ▸ hk)] at hd
  split_ifs at hd <;> exact hd

theorem recover_tape (hω : Valid ω) (hν : Valid ν) (h : incidentBonds U ⊆ internalBonds Λ)
    (hpai : ∀ x ∈ U, ω.2 x = ν.2 x)
    (ht : ∀ e ∈ internalBonds Λ, e ∉ internalBonds U → ω.1 e = ν.1 e)
    {e : LatticeBond} (he : e ∈ internalBonds Λ)
    (hf : (flipNetwork ω c).1 e = (flipNetwork ν d).1 e) : ω.1 e = ν.1 e := by
  apply tape_eq_of_flips hf
  intro k hk
  by_cases hc : flipMark ω c (referenceAt e k) = true
  · exact first_eq_of_marked (p := referenceAt e k) hω hν h hpai ht he hc
  by_cases hd : flipMark ν d (referenceAt e k) = true
  · exact (first_eq_of_marked (p := referenceAt e k) hν hω h (fun x hx => (hpai x hx).symm)
      (fun f h1 h2 => (ht f h1 h2).symm) he hd).symm
  have hl := congrArg Sigma.fst hf
  change (ω.1 e).1 = (ν.1 e).1 at hl
  have heq := congrArg (fun u => tapeEntry u k) hf
  change tapeEntry ((flipNetwork ω c).1 e) k = tapeEntry ((flipNetwork ν d).1 e) k at heq
  rw [tapeEntry_flipNetwork ω c e hk,ite_eq_right hc,
    tapeEntry_flipNetwork ν d e (hl ▸ hk),ite_eq_right hd] at heq
  exact congrArg Prod.fst heq

abbrev BoundaryCode (z : Region Λ U) :=
  (Σ e : ↥(boundaryBonds Λ U), Fin (z.1 e.val).1) → Bool

theorem card_boundaryCode (z : Region Λ U) :
    Fintype.card (BoundaryCode z) = 2 ^ boundaryCopies z := by
  rw [Fintype.card_fun,Fintype.card_bool,card_boundaryCopies]

/-- The elements counted here are old region values. Neither the whole
network nor the coins form part of a value. -/
@[ext] structure RegionOrigin (h : incidentBonds U ⊆ internalBonds Λ) (z : Region Λ U) where
  value : Region Λ U
  witness : ∃ (ω : Network) (c : Address → Bool), Valid ω ∧
    RegionValid h (readRegion Λ U ω) ∧ readRegion Λ U ω = value ∧
    readRegion Λ U (flipNetwork ω c) = z

variable {h : incidentBonds U ⊆ internalBonds Λ} {z : Region Λ U}

def RegionOrigin.code (y : RegionOrigin h z) : BoundaryCode z :=
  fun j => (tapeEntry (y.value.1 j.1.val) j.2.val).1

theorem RegionOrigin.code_injective :
    Function.Injective (RegionOrigin.code (h := h) (z := z)) := by
  intro y v he
  obtain ⟨ω,c,hω,_,ho,hc⟩ := y.witness
  obtain ⟨ν,d,hν,_,hu,hd⟩ := v.witness
  have hnew := hc.trans hd.symm
  have hw : U.restrict ω.2 = U.restrict ν.2 := congrArg Prod.snd hnew
  have hpai (x : Site) (hx : x ∈ U) : ω.2 x = ν.2 x := congrFun hw ⟨x,hx⟩
  have hf (e : LatticeBond) (he : e ∈ internalBonds Λ) :
      (flipNetwork ω c).1 e = (flipNetwork ν d).1 e :=
    congrFun (congrArg Prod.fst hnew) ⟨e,he⟩
  have ht (e : LatticeBond) (he' : e ∈ internalBonds Λ) (hi : e ∉ internalBonds U) :
      ω.1 e = ν.1 e := by
    apply tape_eq_of_flips (hf e he')
    intro k hk
    let i : ↥(internalBonds Λ) := ⟨e,he'⟩
    let b : ↥(boundaryBonds Λ U) := ⟨i,mem_boundaryBonds.mpr hi⟩
    have hl := congrArg Sigma.fst (congrFun (congrArg Prod.fst hc) i)
    change (ω.1 e).1 = (z.1 i).1 at hl
    have hk' : k < (z.1 i).1 := hl ▸ hk
    have hk'' := congrFun he ⟨b,⟨k,hk'⟩⟩
    change (tapeEntry (y.value.1 i) k).1 = (tapeEntry (v.value.1 i) k).1 at hk''
    rw [← ho,← hu] at hk''
    exact hk''
  apply RegionOrigin.ext
  rw [← ho,← hu]
  refine Prod.ext ?_ hw
  funext e
  exact recover_tape hω hν h hpai ht e.property (hf e.val e.property)

instance : Fintype (RegionOrigin h z) :=
  Fintype.ofInjective RegionOrigin.code RegionOrigin.code_injective

theorem card_regionOrigin_le (h : incidentBonds U ⊆ internalBonds Λ) (z : Region Λ U) :
    Fintype.card (RegionOrigin h z) ≤ 2 ^ boundaryCopies z :=
  (Fintype.card_le_of_injective RegionOrigin.code RegionOrigin.code_injective).trans_eq
    (card_boundaryCode z)

theorem RegionOrigin.weight_eq (y : RegionOrigin h z) (β : ℝ) :
    regionWeight β h y.value = regionWeight β h z := by
  obtain ⟨ω,c,hω,hv,ho,hc⟩ := y.witness
  rw [← ho,← hc,regionWeight_flipNetwork β h hω hv c]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end

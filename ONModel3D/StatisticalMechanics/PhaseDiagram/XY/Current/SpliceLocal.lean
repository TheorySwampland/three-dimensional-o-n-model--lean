module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Network
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyInterior

/-! An admissible change inside a finite set keeps all crossing labels
and every pairing outside the set. Two consecutive changes can be
regarded as a single replacement in the union. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

def Admissible (ω : Network) : Prop :=
  Valid ω ∧ ∀ x c, siteFlux (siteTape x ω.1) c = 0

def IsReplacement (ω ω' : Network) : Prop :=
  Admissible ω' ∧ ∃ S : Finset Site,
    (∀ e ∉ internalBonds S, ω'.1 e = ω.1 e) ∧ (∀ x ∉ S, ω'.2 x = ω.2 x)

variable {ω ω' ω'' : Network}

theorem IsReplacement.refl (h : Admissible ω) : IsReplacement ω ω :=
  ⟨h,∅,fun _ _ => rfl,fun _ _ => rfl⟩

theorem IsReplacement.trans (h : IsReplacement ω ω') (h' : IsReplacement ω' ω'') :
    IsReplacement ω ω'' := by
  obtain ⟨_,S,he,hx⟩ := h
  obtain ⟨hv,T,he',hx'⟩ := h'
  refine ⟨hv,S ∪ T,?_,?_⟩
  · intro e hn
    exact (he' e (fun h₁ => hn (internal_mono Finset.subset_union_right h₁))).trans
      (he e (fun h₂ => hn (internal_mono Finset.subset_union_left h₂)))
  · intro x hn
    exact (hx' x (fun hx => hn (Finset.mem_union_right _ hx))).trans
      (hx x (fun hy => hn (Finset.mem_union_left _ hy)))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end

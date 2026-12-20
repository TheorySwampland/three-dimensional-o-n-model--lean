module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.SpliceTape
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.SplicePair

/-! The two freshly adjoined arrows form a two-edge cycle before it
is spliced into the old path. At each end we pair their half-edges
with one another. No pairing of old half-edges is changed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

namespace Splice

variable {ω : Network} {p : Address} {e : LatticeBond} {b : Bool}

def Fresh (ω : Network) (e : LatticeBond) (p : Address) : Prop :=
  sideBond p.1 p.2.1 = e ∧ (p.2.2 = (ω.1 e).1 ∨ p.2.2 = (ω.1 e).1 + 1)

def twin (n : ℕ) (p : Address) : Address :=
  (p.1,p.2.1,Equiv.swap n (n+1) p.2.2)

theorem twin_twice (n : ℕ) (p : Address) : twin n (twin n p) = p := by
  simp [twin,Equiv.swap_apply_self]

theorem Fresh.not_old (h : Fresh ω e p) : ¬CopyExists ω p := by
  unfold CopyExists
  rw [h.1]
  rcases h.2 with h | h <;> omega

theorem Fresh.twin_mem (h : Fresh ω e p) : Fresh ω e (twin (ω.1 e).1 p) := by
  refine ⟨h.1,?_⟩
  change Equiv.swap (ω.1 e).1 ((ω.1 e).1 + 1) p.2.2 = _ ∨
    Equiv.swap (ω.1 e).1 ((ω.1 e).1 + 1) p.2.2 = _
  rcases h.2 with hk | hk
  · exact Or.inr (by rw [hk,Equiv.swap_apply_left])
  · exact Or.inl (by rw [hk,Equiv.swap_apply_right])

theorem Fresh.exists_copy (h : Fresh ω e p) (w : Site → SitePair) :
    CopyExists (extendAt ω e,w) p := by
  change p.2.2 < (extendAt ω e (sideBond p.1 p.2.1)).1
  rw [h.1,extendAt_self]
  change p.2.2 < (ω.1 e).1 + 2
  rcases h.2 with hk | hk <;> omega

theorem Fresh.reverses (h : Fresh ω e p) (w : Site → SitePair) :
    (copyAt (extendAt ω e,w) (twin (ω.1 e).1 p)).1 = !(copyAt (extendAt ω e,w) p).1 := by
  simp only [copyAt,twin,h.1,extendAt_self]
  rcases h.2 with hk | hk
  · rw [hk,Equiv.swap_apply_left,extendTape_second,extendTape_first]
    rfl
  · rw [hk,Equiv.swap_apply_right,extendTape_first,extendTape_second]
    rfl

theorem Fresh.occupied {w : Site → SitePair} (h : Fresh ω e p)
    (hp : IsAt (extendAt ω e,w) b p) :
    IsAt (extendAt ω e,w) (!b) (twin (ω.1 e).1 p) := by
  refine (isAt_iff_orientation _ _ _).mpr ⟨h.twin_mem.exists_copy _,?_⟩
  rw [h.reverses w,((isAt_iff_orientation _ _ _).mp hp).2]
  change (!orientation b p.2.1.2) = orientation (!b) p.2.1.2
  cases b <;> simp [orientation]

theorem old_or_fresh (e : LatticeBond) {w : Site → SitePair}
    (h : IsAt (extendAt ω e,w) b p) : IsAt ω b p ∨ Fresh ω e p := by
  by_cases ho : CopyExists ω p
  · left
    apply (isAt_iff_orientation _ _ _).mpr
    refine ⟨ho,?_⟩
    rw [← copyAt_extendAt e w ho]
    exact ((isAt_iff_orientation _ _ _).mp h).2
  right
  have he := h.copyExists
  change p.2.2 < (extendAt ω e (sideBond p.1 p.2.1)).1 at he
  unfold CopyExists at ho
  by_cases hd : sideBond p.1 p.2.1 = e
  · refine ⟨hd,?_⟩
    rw [hd,extendAt_self] at he
    change p.2.2 < (ω.1 e).1 + 2 at he
    rw [hd] at ho
    omega
  · rw [extendAt_other _ _ hd] at he
    exact (ho he).elim

open scoped Classical in
def addPair (ω : Network) (e : LatticeBond) (p : Address) : Address :=
  if Fresh ω e p then twin (ω.1 e).1 p else pairAddress ω.2 p

theorem addPair_old (e : LatticeBond) (h : IsAt ω b p) :
    addPair ω e p = pairAddress ω.2 p := by
  have hn : ¬Fresh ω e p := fun hf => hf.not_old h.copyExists
  rw [addPair,ite_eq_right hn]

theorem Fresh.addPair_eq (h : Fresh ω e p) :
    addPair ω e p = twin (ω.1 e).1 p := by rw [addPair,ite_eq_left h]

theorem partner_addPair (h : Valid ω) (e : LatticeBond) :
    Partner (extendAt ω e,ω.2) (addPair ω e) where
  site p := by unfold addPair; split <;> rfl
  opposite b p hp := by
    rcases old_or_fresh e hp with ho | hf
    · rw [addPair_old e ho]
      exact isAt_extendAt e _ (ho.paired h)
    · rw [hf.addPair_eq]
      exact hf.occupied hp
  twice b p hp := by
    rcases old_or_fresh e hp with ho | hf
    · rw [addPair_old e ho,addPair_old e (ho.paired h),pairAddress_involutive _ _]
    · rw [hf.addPair_eq,hf.twin_mem.addPair_eq,twin_twice]

theorem addPair_out (ω : Network) (e : LatticeBond) (p : Address)
    (hp : p.1 ∉ ({e.1,target e} : Finset Site)) : addPair ω e p = pairAddress ω.2 p := by
  have hn : ¬Fresh ω e p := by
    intro hf
    have he := sideBond_mem p.1 p.2.1
    rw [hf.1,mem_incident] at he
    apply hp
    rcases he with h | h
    · exact Finset.mem_insert.mpr (.inl (Finset.mem_singleton.mp h).symm)
    · exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr (Finset.mem_singleton.mp h).symm))
  rw [addPair,ite_eq_right hn]

end Splice

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end

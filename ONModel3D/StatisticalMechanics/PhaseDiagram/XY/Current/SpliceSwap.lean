module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.SplicePair

/-! Switching two departures at the same site conjugates the
undirected pairing by a transposition. Arrival addresses stay fixed.
Only the two selected departures change predecessor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

namespace Splice

variable {ω : Network} {p q : Address}

theorem swap_site (hs : p.1 = q.1) (z : Address) : (Equiv.swap p q z).1 = z.1 := by
  rw [Equiv.swap_apply_def]
  split
  · next h => exact hs.symm.trans (congrArg Prod.fst h.symm)
  · split
    · next h => exact hs.trans (congrArg Prod.fst h.symm)
    · rfl

theorem swap_arrival (hp : IsAt ω false p) (hq : IsAt ω false q)
    {z : Address} (hz : IsAt ω true z) : Equiv.swap p q z = z := by
  refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
  · rintro rfl
    exact hp.not_opposite hz
  · rintro rfl
    exact hq.not_opposite hz

theorem swap_occupied (hp : IsAt ω false p) (hq : IsAt ω false q)
    {b : Bool} {z : Address} (hz : IsAt ω b z) : IsAt ω b (Equiv.swap p q z) := by
  cases b
  · rw [Equiv.swap_apply_def]
    split
    · exact hq
    · split
      · exact hp
      · exact hz
  · rwa [swap_arrival hp hq hz]

/-- The matching after swapping the two exits. -/
def exchanged (ω : Network) (p q z : Address) : Address :=
  Equiv.swap p q (pairAddress ω.2 (Equiv.swap p q z))

theorem partner_exchanged (hv : Valid ω) (hp : IsAt ω false p) (hq : IsAt ω false q)
    (hs : p.1 = q.1) : Partner ω (exchanged ω p q) where
  site z := (swap_site hs _).trans (swap_site hs z)
  opposite _ _ hz := swap_occupied hp hq ((swap_occupied hp hq hz).paired hv)
  twice _ z _ := by
    unfold exchanged
    rw [Equiv.swap_apply_self,pairAddress_involutive _ _,Equiv.swap_apply_self]

theorem exchange (h : Admissible ω) (hp : IsAt ω false p) (hq : IsAt ω false q)
    (hs : p.1 = q.1) :
    ∃ τ : Network, IsReplacement ω τ ∧ τ.1 = ω.1 ∧
      ∀ z, IsAt ω false z → predecessor τ z = predecessor ω (Equiv.swap p q z) := by
  have hout (z : Address) (hz : z.1 ∉ ({p.1} : Finset Site)) :
      exchanged ω p q z = pairAddress ω.2 z := by
    have h₁ : z.1 ≠ p.1 := fun he => hz (Finset.mem_singleton.mpr he)
    have h₂ : z.1 ≠ q.1 := fun he => h₁ (he.trans hs.symm)
    have hu : Equiv.swap p q z = z := Equiv.swap_apply_of_ne_of_ne
      (fun he => h₁ (congrArg Prod.fst he)) (fun he => h₂ (congrArg Prod.fst he))
    rw [exchanged,hu]
    apply Equiv.swap_apply_of_ne_of_ne
    · intro he
      have he' := congrArg Prod.fst he
      exact h₁ he'
    · intro he
      have he' := congrArg Prod.fst he
      exact h₂ he'
  obtain ⟨w,hw,he⟩ := realize h.1 ω.1 {p.1} (fun _ _ => rfl) h.2
    (partner_exchanged h.1 hp hq hs) hout
  refine ⟨(ω.1,w),hw,rfl,?_⟩
  intro z hz
  have ht : IsAt ω true (pairAddress ω.2 (Equiv.swap p q z)) :=
    (swap_occupied hp hq hz).paired h.1
  change cross (pairAddress w z) = cross (pairAddress ω.2 (Equiv.swap p q z))
  rw [he false z hz,exchanged,swap_arrival hp hq ht]

end Splice

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end

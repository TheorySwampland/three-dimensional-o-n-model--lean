module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.LabelStepOrbitEvent

/-! A fixed enumeration supplies one address for each orbit. Choices are
read only on infinite orbits of departures. Translating the network can
change the chosen addresses, so a permutation of the coin coordinates
is exhibited for each fixed sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open scoped Classical

def enumeration : ℕ → Address := (exists_surjective_nat Address).choose

theorem exists_enumerated (ω : Network) (p : Address) :
    ∃ n, (stepPerm ω).SameCycle p (enumeration n) := by
  obtain ⟨n,hn⟩ := (exists_surjective_nat Address).choose_spec p
  exact ⟨n,hn.symm.sameCycle _⟩

/-- Extending the choice to all permutation cycles simplifies reindexing.
Only actual departures will contribute to the random reversal. -/
def representative (ω : Network) (p : Address) : Address :=
  enumeration (Nat.find (exists_enumerated ω p))

theorem sameCycle_representative (ω : Network) (p : Address) :
    (stepPerm ω).SameCycle p (representative ω p) :=
  Nat.find_spec (exists_enumerated ω p)

theorem representative_eq_iff (ω : Network) (p q : Address) :
    representative ω p = representative ω q ↔ (stepPerm ω).SameCycle p q := by
  constructor
  · intro he
    have h := sameCycle_representative ω p
    rw [he] at h
    exact h.trans (sameCycle_representative ω q).symm
  · intro h
    unfold representative
    apply congrArg enumeration
    apply Nat.find_congr'
    intro n
    exact ⟨fun hn => h.symm.trans hn,fun hn => h.trans hn⟩

theorem representative_idem (ω : Network) (p : Address) :
    representative ω (representative ω p) = representative ω p :=
  (representative_eq_iff _ _ _).mpr (sameCycle_representative ω p).symm

theorem representative_ne {ω : Network} {p q : Address}
    (hp : InfiniteOrbit ω p) (hq : InfiniteOrbit ω q) (h : ¬SameOrbit ω p q) :
    representative ω p ≠ representative ω q :=
  fun he => h ⟨hp.1,hq.1,(representative_eq_iff _ _ _).mp he⟩

theorem measurableSet_sameCycle (p q : Address) :
    MeasurableSet {ω | (stepPerm ω).SameCycle p q} := by
  simp only [Equiv.Perm.SameCycle,Set.ofPred_exists]
  exact MeasurableSet.iUnion fun n => (measurable_step_zpow p n) (measurableSet_singleton q)

theorem measurable_representative (p : Address) : Measurable fun ω => representative ω p :=
  (measurable_of_countable enumeration).comp (measurable_find
    (p := fun ω n => (stepPerm ω).SameCycle p (enumeration n))
    (fun ω => exists_enumerated ω p) (fun n => measurableSet_sameCycle p (enumeration n)))

def flipChoice (ω : Network) (coins : Address → Bool) (p : Address) : Bool :=
  if InfiniteOrbit ω p then coins (representative ω p) else false

theorem flipChoice_of_infinite {ω : Network} {p : Address} (coins : Address → Bool)
    (h : InfiniteOrbit ω p) : flipChoice ω coins p = coins (representative ω p) :=
  ite_eq_left h

theorem flipChoice_of_not_infinite {ω : Network} {p : Address} (coins : Address → Bool)
    (h : ¬InfiniteOrbit ω p) : flipChoice ω coins p = false :=
  ite_eq_right h

theorem flipChoice_sameOrbit {ω : Network} {p q : Address} (coins : Address → Bool)
    (hpq : SameOrbit ω p q) : flipChoice ω coins p = flipChoice ω coins q := by
  simp only [flipChoice,hpq.infiniteOrbit_iff,(representative_eq_iff _ _ _).mpr hpq.2.2]

theorem measurable_flipChoice (p : Address) :
    Measurable fun z : Network × (Address → Bool) => flipChoice z.1 z.2 p := by
  have hm : Measurable fun z : (Address → Bool) × Address => z.1 z.2 :=
    measurable_from_prod_countable_left fun i => measurable_pi_apply i
  exact Measurable.ite (measurable_fst (measurableSet_infiniteOrbit p))
    (hm.comp (measurable_snd.prodMk ((measurable_representative p).comp measurable_fst)))
    measurable_const

theorem sameCycle_shift (a : Site) (ω : Network) (p q : Address) :
    (stepPerm (shiftNetwork a ω)).SameCycle p q ↔
      (stepPerm ω).SameCycle (moveAddress a p) (moveAddress a q) := by
  unfold Equiv.Perm.SameCycle
  apply exists_congr
  intro n
  rw [← (moveAddress a).injective.eq_iff,moveAddress_zpow]

def pulledRepresentative (a : Site) (ω : Network) (p : Address) : Address :=
  (moveAddress a).symm (representative ω (moveAddress a p))

theorem sameCycle_pulled (a : Site) (ω : Network) (p : Address) :
    (stepPerm (shiftNetwork a ω)).SameCycle p (pulledRepresentative a ω p) := by
  rw [sameCycle_shift,pulledRepresentative,Equiv.apply_symm_apply]
  exact sameCycle_representative _ _

theorem pulledRepresentative_eq {a : Site} {ω : Network} {p q : Address}
    (h : (stepPerm (shiftNetwork a ω)).SameCycle p q) :
    pulledRepresentative a ω p = pulledRepresentative a ω q :=
  congrArg (moveAddress a).symm ((representative_eq_iff _ _ _).mpr ((sameCycle_shift _ _ _ _).mp h))

/-- Exchange the two candidate representatives within each cycle. -/
def exchangeRepresentative (a : Site) (ω : Network) (p : Address) : Address :=
  Equiv.swap (representative (shiftNetwork a ω) p) (pulledRepresentative a ω p) p

theorem sameCycle_exchange (a : Site) (ω : Network) (p : Address) :
    (stepPerm (shiftNetwork a ω)).SameCycle p (exchangeRepresentative a ω p) := by
  rw [exchangeRepresentative,Equiv.swap_apply_def]
  split
  · exact sameCycle_pulled _ _ _
  · split
    · exact sameCycle_representative _ _
    · exact Equiv.Perm.SameCycle.rfl

theorem exchangeRepresentative_involutive (a : Site) (ω : Network) :
    Function.Involutive (exchangeRepresentative a ω) := by
  intro p
  have h := (sameCycle_exchange a ω p).symm
  rw [exchangeRepresentative,(representative_eq_iff _ _ _).mpr h,pulledRepresentative_eq h]
  exact Equiv.swap_apply_self _ _ _

def coinPerm (a : Site) (ω : Network) : Equiv.Perm Address :=
  ((exchangeRepresentative_involutive a ω).toPerm _).trans (moveAddress a)

theorem coinPerm_representative (a : Site) (ω : Network) (p : Address) :
    coinPerm a ω (representative (shiftNetwork a ω) p) = representative ω (moveAddress a p) := by
  have h := (sameCycle_representative (shiftNetwork a ω) p).symm
  change moveAddress a (exchangeRepresentative a ω (representative (shiftNetwork a ω) p)) = _
  rw [exchangeRepresentative,representative_idem,pulledRepresentative_eq h,Equiv.swap_apply_left,
    pulledRepresentative,Equiv.apply_symm_apply]

theorem flipChoice_shift (a : Site) (ω : Network) (coins : Address → Bool) (p : Address) :
    flipChoice (shiftNetwork a ω) (coins ∘ coinPerm a ω) p = flipChoice ω coins (moveAddress a p) := by
  simp only [flipChoice,infiniteOrbit_shift,Function.comp_apply,coinPerm_representative]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end

module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Flip
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyNetwork

/-! Reversing infinite orbits preserves both conservation laws. A
disagreement of old first directions propagates along a paired strand
until it reaches the boundary. An infinite strand cannot stay among
the finitely many numbered departures of the inner region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

variable {ω ν : Network} {p : Address} {Λ U : Finset Site}

theorem RegionValid.flipNetwork {h : incidentBonds U ⊆ internalBonds Λ}
    (hz : RegionValid h (readRegion Λ U ω)) (hω : Valid ω) (coins : Address → Bool) :
    RegionValid h (readRegion Λ U (Label.flipNetwork ω coins)) :=
  ⟨fun x => siteFlux_flipNetwork hω coins x.val (hz.1 x),
    fun x => valid_flipNetwork hω coins x.val⟩

theorem regionWeight_flipNetwork (β : ℝ) (h : incidentBonds U ⊆ internalBonds Λ)
    (hω : Valid ω) (hz : RegionValid h (readRegion Λ U ω)) (coins : Address → Bool) :
    regionWeight β h (readRegion Λ U (flipNetwork ω coins)) = regionWeight β h (readRegion Λ U ω) := by
  rw [regionWeight,ite_eq_left (hz.flipNetwork hω coins),regionWeight,ite_eq_left hz]
  rfl

theorem InfiniteOrbit.exits (hp : InfiniteOrbit ω p) (hω : Valid ω) (U : Finset Site) :
    ∃ n : ℕ, ((successor ω)^[n] p).1 ∉ U := by
  let tr (n : ℕ) := (successor ω)^[n] p
  have hi : Function.Injective tr := by
    intro i j he
    apply Nat.cast_injective (R := ℤ)
    apply hp.2
    simp only [zpow_natCast]
    exact he
  let f : (Σ x : ↥U, HalfEdge (lengths (siteTape x.val ω.1))) → Address :=
    fun q => (q.1.val,indexOf q.2)
  by_contra! hall
  apply Set.infinite_range_of_injective hi
  refine (Set.finite_range f).subset ?_
  rintro _ ⟨n,rfl⟩
  have hd : IsAt ω false (tr n) := by
    have hn := (sameOrbit_zpow hω hp.1 (n : ℤ)).2.1
    rw [zpow_natCast] at hn
    exact hn
  obtain ⟨j,hj,_⟩ := hd
  exact ⟨⟨⟨(tr n).1,hall n⟩,j⟩,Prod.ext rfl hj⟩

theorem sideBond_internal_iff (U : Finset Site) (p : Address) :
    sideBond p.1 p.2.1 ∈ internalBonds U ↔ p.1 ∈ U ∧ (cross p).1 ∈ U := by
  rcases p with ⟨x,⟨i,b⟩,k⟩
  cases b <;> simp [mem_internal,sideBond,cross,displacement,target,← sub_eq_add_neg,and_comm]

theorem IsAt.of_bond_eq {b : Bool} (hp : IsAt ω b p)
    (he : ω.1 (sideBond p.1 p.2.1) = ν.1 (sideBond p.1 p.2.1)) : IsAt ν b p := by
  rw [IsAt,occupied_iff_copy,siteTape] at hp ⊢
  rwa [← he]

/-- Two valid networks with the same inner matchings and boundary tapes
have the same departure direction along every infinite orbit segment
in the region, even if their exteriors differ. -/
theorem InfiniteOrbit.departure_eq (hp : InfiniteOrbit ω p) (hω : Valid ω) (hν : Valid ν)
    (h : incidentBonds U ⊆ internalBonds Λ)
    (hpai : ∀ x ∈ U, ω.2 x = ν.2 x)
    (ht : ∀ e ∈ internalBonds Λ, e ∉ internalBonds U → ω.1 e = ν.1 e)
    (he : sideBond p.1 p.2.1 ∈ internalBonds Λ) : IsAt ν false p := by
  by_contra hn
  let tr (n : ℕ) := (successor ω)^[n] p
  have hd (n : ℕ) : IsAt ω false (tr n) := by
    have hi := (sameOrbit_zpow hω hp.1 (n : ℤ)).2.1
    rw [zpow_natCast] at hi
    exact hi
  have inner (q : Address) (hq : IsAt ω false q) (hne : ¬IsAt ν false q)
      (hb : sideBond q.1 q.2.1 ∈ internalBonds Λ) : q.1 ∈ U ∧ (cross q).1 ∈ U := by
    apply (sideBond_internal_iff _ _).mp
    exact not_not.mp fun ho => hne (hq.of_bond_eq (ht _ hb ho))
  have htr (n : ℕ) : ¬IsAt ν false (tr n) ∧ (tr n).1 ∈ U ∧ (cross (tr n)).1 ∈ U := by
    induction n with
    | zero => exact ⟨hn,inner p hp.1 hn he⟩
    | succ n ih =>
      have hs : tr (n+1) = successor ω (tr n) := Function.iterate_succ_apply' _ _ _
      have hx : (tr (n+1)).1 ∈ U := by rw [hs]; exact ih.2.2
      have hstep : tr (n+1) = successor ν (tr n) := by
        rw [hs,successor,successor,pairAddress,pairAddress,hpai _ ih.2.2]
      have hn' : ¬IsAt ν false (tr (n+1)) := by
        rw [hstep]
        intro hy
        have hh := hy.predecessor hν
        rw [predecessor_successor] at hh
        exact ih.1 hh
      exact ⟨hn',inner _ (hd _) hn' (h (incident_mono (Finset.singleton_subset_iff.mpr hx)
        (sideBond_mem _ _)))⟩
  obtain ⟨n,hout⟩ := hp.exits hω U
  exact hout (htr n).2.1

theorem first_eq_of_marked (hω : Valid ω) (hν : Valid ν)
    (h : incidentBonds U ⊆ internalBonds Λ)
    (hpai : ∀ x ∈ U, ω.2 x = ν.2 x)
    (ht : ∀ e ∈ internalBonds Λ, e ∉ internalBonds U → ω.1 e = ν.1 e)
    (he : sideBond p.1 p.2.1 ∈ internalBonds Λ)
    {coins : Address → Bool} (hm : flipMark ω coins p = true) :
    (copyAt ω p).1 = (copyAt ν p).1 := by
  have hh (q : Address) (hq : sideBond q.1 q.2.1 ∈ internalBonds Λ)
      (hc : flipChoice ω coins q = true) : (copyAt ω q).1 = (copyAt ν q).1 := by
    have hi : InfiniteOrbit ω q := by
      by_contra hn
      rw [flipChoice_of_not_infinite coins hn] at hc
      contradiction
    have hd := hi.departure_eq hω hν h hpai ht hq
    exact ((isAt_false_iff _ _).mp hi.1).2.trans ((isAt_false_iff _ _).mp hd).2.symm
  rw [flipMark,Bool.or_eq_true] at hm
  rcases hm with hc | hc
  · exact hh p he hc
  · rw [← copyAt_cross ω p,← copyAt_cross ν p]
    apply hh (cross p) _ hc
    change sideBond (p.1 + displacement p.2.1) (otherSide p.2.1) ∈ internalBonds Λ
    rwa [sideBond_other]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end

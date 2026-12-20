module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.PalmNetworkOrbit

/-! Matching the past of one departure and the future of another in a
modified network identifies their orbit averages. The lengths of the two
finite connecting pieces may be different. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open Filter
open scoped Topology

variable {ω ω' : Network} {p q w : Address} {r s : ℝ}

theorem sameOrbit_iterate_next (hv : Valid ω) (hp : IsAt ω false p) (n : ℕ) :
    SameOrbit ω p ((successor ω)^[n] p) := by
  have h := sameOrbit_zpow hv hp n
  rw [zpow_natCast] at h
  exact h

theorem sameOrbit_iterate_prev (hv : Valid ω) (hp : IsAt ω false p) (n : ℕ) :
    SameOrbit ω p ((predecessor ω)^[n] p) := by
  have h := sameOrbit_zpow hv hp (-(n : ℤ))
  rw [zpow_neg,zpow_natCast,← inv_pow] at h
  exact h

theorem HasOrbitAverage.next (h : HasOrbitAverage ω p r) :
    HasOrbitAverage ω (successor ω p) r := by
  refine ⟨(tendsto_birkhoffAverage_shift_iff 1).mpr h.1,
    (tendsto_birkhoffAverage_shift_iff 1).mp ?_⟩
  simpa only [Function.iterate_one,predecessor_successor] using h.2

theorem HasOrbitAverage.prev (h : HasOrbitAverage ω p r) :
    HasOrbitAverage ω (predecessor ω p) r := by
  refine ⟨(tendsto_birkhoffAverage_shift_iff 1).mp ?_,
    (tendsto_birkhoffAverage_shift_iff 1).mpr h.2⟩
  simpa only [Function.iterate_one,successor_predecessor] using h.1

theorem HasOrbitAverage.of_sameOrbit (h : HasOrbitAverage ω p r) (hpq : SameOrbit ω p q) :
    HasOrbitAverage ω q r := by
  obtain ⟨k,rfl⟩ := hpq.2.2
  clear hpq
  match k with
  | (m : ℕ) =>
    rw [zpow_natCast]
    change HasOrbitAverage ω ((successor ω)^[m] p) r
    induction m with
    | zero => exact h
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ih.next
  | .negSucc m =>
    rw [zpow_negSucc,← inv_pow]
    change HasOrbitAverage ω ((predecessor ω)^[m + 1] p) r
    induction m with
    | zero => exact h.prev
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ih.prev

/-- A new departure sees, after finite initial segments, the old past
at `p` and the old future at `q`. -/
def JoinsTails (ω : Network) (p q : Address) (ω' : Network) (w : Address) : Prop :=
  IsAt ω' false w ∧ ∃ a b c d : ℕ,
    (∀ᶠ n in atTop, addressReading ω ((predecessor ω)^[n + a] p) =
      addressReading ω' ((predecessor ω')^[n + b] w)) ∧
    (∀ᶠ n in atTop, addressReading ω ((successor ω)^[n + c] q) =
      addressReading ω' ((successor ω')^[n + d] w))

theorem JoinsTails.eq_average (hj : JoinsTails ω p q ω' w) (hw : AllOrbitAverages ω')
    (hp : HasOrbitAverage ω p r) (hq : HasOrbitAverage ω q s) : r = s := by
  obtain ⟨hi,_,_,_,_,h₁,h₂⟩ := hj
  obtain ⟨t,ht⟩ := hw w hi
  exact (tendsto_nhds_unique (tendsto_birkhoffAverage_of_tail h₁ hp.2) ht.2).trans
    (tendsto_nhds_unique ht.1 (tendsto_birkhoffAverage_of_tail h₂ hq.1))

/-- Equality of existing two-sided averages on any two infinite lines.
This does not assert that the network has an infinite line. -/
def CommonInfiniteAverage (ω : Network) : Prop :=
  ∀ p q, InfiniteOrbit ω p → InfiniteOrbit ω q → ∀ r s,
    HasOrbitAverage ω p r → HasOrbitAverage ω q s → r = s

theorem commonInfiniteAverage_of_joins
    (hjoin : ∀ p q, InfiniteOrbit ω p → InfiniteOrbit ω q → ¬SameOrbit ω p q →
      ∃ ω' w, JoinsTails ω p q ω' w ∧ AllOrbitAverages ω') :
    CommonInfiniteAverage ω := by
  intro p q hp hq r s hr hs
  by_cases hpq : SameOrbit ω p q
  · exact (hr.of_sameOrbit hpq).unique hs
  obtain ⟨ω',w,hj,hw⟩ := hjoin p q hp hq hpq
  exact hj.eq_average hw hr hs

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end

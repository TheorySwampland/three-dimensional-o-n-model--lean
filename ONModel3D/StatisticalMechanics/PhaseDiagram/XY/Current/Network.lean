module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.LabelMatchingSite
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Stationary

/-! The paired graph is recorded by its two directions per numbered copy
and by unoriented local pairings. The compatibility predicate is measurable
even on the ambient product, before imposing conservation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open Filter MeasureTheory
open scoped Topology ENNReal

abbrev Network := (LatticeBond → BondTape) × (Site → SitePair)

def Valid (ω : Network) : Prop := ∀ x, Fits (siteTape x ω.1) (ω.2 x)

def shiftTape (a : Site) (u : LatticeBond → BondTape) : LatticeBond → BondTape :=
  fun e => u (a + e.1,e.2)

def shiftNetwork (a : Site) (ω : Network) : Network :=
  (shiftTape a ω.1,fun y => ω.2 (a+y))

theorem measurable_shiftTape (a : Site) : Measurable (shiftTape a) :=
  Measurable.of_eval fun e => measurable_pi_apply (moveBond a e)

theorem measurable_shiftNetwork (a : Site) : Measurable (shiftNetwork a) :=
  ((measurable_shiftTape a).comp measurable_fst).prodMk
    (Measurable.of_eval fun y => (measurable_pi_apply (a+y)).comp measurable_snd)

theorem shiftNetwork_zero (ω : Network) : shiftNetwork 0 ω = ω := by
  apply Prod.ext
  · funext e
    simp [shiftNetwork,shiftTape]
  · funext x
    simp [shiftNetwork]

theorem shiftNetwork_add (a b : Site) (ω : Network) :
    shiftNetwork a (shiftNetwork b ω) = shiftNetwork (b+a) ω := by
  apply Prod.ext
  · funext e
    simp only [shiftNetwork,shiftTape,add_assoc]
  · funext x
    simp only [shiftNetwork,add_assoc]

theorem shiftNetwork_neg (a : Site) (ω : Network) : shiftNetwork (-a) (shiftNetwork a ω) = ω := by
  rw [shiftNetwork_add,add_neg_cancel,shiftNetwork_zero]

theorem measurableSet_valid : MeasurableSet {ω : Network | Valid ω} := by
  simp only [Valid,Set.ofPred_forall]
  refine MeasurableSet.iInter fun x => ?_
  exact (((measurable_siteTape x).comp (measurable_fst (β := Site → SitePair))).prodMk
    ((measurable_pi_apply x).comp measurable_snd)) measurableSet_fits

theorem Valid.shift {ω : Network} (h : Valid ω) (a : Site) : Valid (shiftNetwork a ω) := by
  intro x
  change Fits (siteTape x (fun e => ω.1 (a + e.1,e.2))) (ω.2 (a+x))
  rw [siteTape_shift]
  exact h (a+x)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end

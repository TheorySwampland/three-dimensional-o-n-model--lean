module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.DivergenceJoin

/-! Reversal on a prescribed set of interior copies. When the mask
selects both halves of each retained pair together there is no source
at any vertex. The reversal therefore preserves the fully paired box
law restricted to this event, including its zero-mass atoms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open Filter MeasureTheory
open scoped Topology ENNReal

namespace Loop

variable {β : ℝ} {Λ : Finset Site}

def boxTurn (M : BoxMask Λ) : Decorated Λ Λ → Decorated Λ Λ :=
  switchDecorated (fun _ _ => M)

theorem boxTurn_involutive (M : BoxMask Λ) : Function.Involutive (boxTurn M) :=
  switchDecorated_involutive _

def boxClosed (M : BoxMask Λ) : Set (Decorated Λ Λ) :=
  {z | ClosedOn (Finset.Subset.refl Λ) M z.2}

theorem boxTurn_mem (M : BoxMask Λ) (z : Decorated Λ Λ) :
    boxTurn M z ∈ boxClosed M ↔ z ∈ boxClosed M := Iff.rfl

theorem decoratedLaw_turn_atom (hβ : 0 ≤ β) {M : BoxMask Λ} (hm : InternalMask M)
    {z : Decorated Λ Λ} (hz : z ∈ boxClosed M) :
    (decoratedLaw hβ Λ Λ (Finset.Subset.refl Λ)).toMeasure {boxTurn M z} =
      (decoratedLaw hβ Λ Λ (Finset.Subset.refl Λ)).toMeasure {z} := by
  let h := Finset.Subset.refl Λ
  let μ := (decoratedLaw hβ Λ Λ h).toMeasure
  have ha (u : Decorated Λ Λ) (hu : u ∈ boxClosed M) : μ {u} ≤ μ {boxTurn M u} := by
    by_cases h0 : μ {u} = 0
    · exact h0.trans_le zero_le
    obtain ⟨hf,hp⟩ := ae_iff_of_countable.mp (decoratedLaw_support hβ h) u h0
    have hc : ClosedOn h M u.2 := hu
    have he (x : ↥Λ) : selectedIn M u.1 x = (0 : ↥Λ → ℤ) x :=
      selectedIn_zero_of_fits (hp x) (hc x)
    apply le_of_eq
    apply (measureReal_eq_measureReal_iff).mp
    rw [show μ = (decoratedLaw hβ Λ Λ h).toMeasure from rfl,decoratedLaw_singleton,
      decoratedLaw_singleton]
    exact decoratedMass_switchBox β hf hp hm hc he
  have hr := ha (boxTurn M z) ((boxTurn_mem _ _).mpr hz)
  rw [boxTurn_involutive M z] at hr
  exact le_antisymm hr (ha z hz)

theorem preserving_boxTurn (hβ : 0 ≤ β) {M : BoxMask Λ} (hm : InternalMask M) :
    MeasurePreserving (boxTurn M)
      ((decoratedLaw hβ Λ Λ (Finset.Subset.refl Λ)).toMeasure.restrict (boxClosed M))
      ((decoratedLaw hβ Λ Λ (Finset.Subset.refl Λ)).toMeasure.restrict (boxClosed M)) := by
  refine ⟨measurable_of_countable _,Measure.ext_of_singleton fun z => ?_⟩
  have hs : boxTurn M ⁻¹' {z} = {boxTurn M z} := by
    ext u
    change boxTurn M u = z ↔ u = boxTurn M z
    exact (boxTurn_involutive M).eq_iff
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton z),hs,
    Measure.restrict_apply (measurableSet_singleton _),
    Measure.restrict_apply (measurableSet_singleton _)]
  by_cases h : z ∈ boxClosed M
  · rw [Set.singleton_inter_of_mem ((boxTurn_mem _ _).mpr h),Set.singleton_inter_of_mem h]
    exact decoratedLaw_turn_atom hβ hm h
  · rw [Set.singleton_inter_of_notMem (mt (boxTurn_mem _ _).mp h),Set.singleton_inter_of_notMem h]

end Loop

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end

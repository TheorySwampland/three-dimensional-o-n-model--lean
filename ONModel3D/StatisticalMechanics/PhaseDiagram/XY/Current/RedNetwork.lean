module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.PairingLaw
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.RedCondition

/-! The paired network retains the entire ergodic red factor. Restricting
to a translation-invariant event scales all red readings, even when the
event also uses the blue counts, numbering and pairings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open Filter MeasureTheory

variable {β : ℝ} {s : Set Network}

theorem networkLaw_red (hβ : 0 ≤ β) :
    MeasurePreserving (fun ω : Network => readCounts .red ω.1)
      (networkLaw hβ).toMeasure (limitLaw .red hβ).toMeasure := by
  have h : MeasurePreserving Prod.fst (pairLaw hβ).toMeasure (limitLaw .red hβ).toMeasure :=
    measurePreserving_fst
  exact h.comp (networkLaw_readPair hβ)

theorem networkLaw_red_restrict (hβ : 0 ≤ β) (hs : MeasurableSet s)
    (hi : ∀ a : Site, shiftNetwork a ⁻¹' s =ᵐ[(networkLaw hβ).toMeasure] s) :
    ((networkLaw hβ).toMeasure.restrict s).map (fun ω => readCounts .red ω.1) =
      (networkLaw hβ).toMeasure s • (limitLaw .red hβ).toMeasure :=
  red_restrict_map hβ (one_ne_zero : (1 : Site) ≠ 0)
    (networkLaw_stationary hβ 1) (networkLaw_red hβ) (Eventually.of_forall fun _ => rfl)
    hs (hi 1)

theorem networkLaw_red_condExp (hβ : 0 ≤ β) (hs : MeasurableSet s)
    (hi : ∀ a : Site, shiftNetwork a ⁻¹' s =ᵐ[(networkLaw hβ).toMeasure] s) :
    (networkLaw hβ).toMeasure[s.indicator (1 : Network → ℝ) |
      MeasurableSpace.comap (fun ω : Network => readCounts .red ω.1) inferInstance]
      =ᵐ[(networkLaw hβ).toMeasure] fun _ => (networkLaw hβ).toMeasure.real s :=
  red_indicator_condExp hβ (one_ne_zero : (1 : Site) ≠ 0)
    (networkLaw_stationary hβ 1) (networkLaw_red hβ) (Eventually.of_forall fun _ => rfl)
    hs (hi 1)

theorem networkLaw_red_count (hβ : 0 ≤ β) (hs : MeasurableSet s)
    (hi : ∀ a : Site, shiftNetwork a ⁻¹' s =ᵐ[(networkLaw hβ).toMeasure] s)
    (e : LatticeBond) :
    (∫ ω in s, (count (readCounts .red ω.1) e : ℝ) ∂(networkLaw hβ).toMeasure) =
      (networkLaw hβ).toMeasure.real s * (β * readings (plusState β) (bondValue 2 e)) :=
  red_setIntegral_count hβ (one_ne_zero : (1 : Site) ≠ 0)
    (networkLaw_stationary hβ 1) (networkLaw_red hβ) (Eventually.of_forall fun _ => rfl)
    hs (hi 1) e

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end

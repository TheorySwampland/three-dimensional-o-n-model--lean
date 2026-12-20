module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.PairingLaw
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.BlueCondition

/-! The free bond count has its original conditional mean on every
translation-invariant event of the paired network. The event may depend
on the numbering, pairings and both counts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open Filter MeasureTheory

variable {β : ℝ} {s : Set Network}

theorem networkLaw_blue (hβ : 0 ≤ β) :
    MeasurePreserving (fun ω : Network => readCounts .blue ω.1)
      (networkLaw hβ).toMeasure (limitLaw .blue hβ).toMeasure := by
  have h : MeasurePreserving Prod.snd (pairLaw hβ).toMeasure (limitLaw .blue hβ).toMeasure :=
    measurePreserving_snd
  exact h.comp (networkLaw_readPair hβ)

theorem networkLaw_blue_count (hβ : 0 ≤ β) (hs : MeasurableSet s)
    (hi : ∀ a : Site, shiftNetwork a ⁻¹' s =ᵐ[(networkLaw hβ).toMeasure] s)
    (e : LatticeBond) :
    (∫ ω in s, (count (readCounts .blue ω.1) e : ℝ) ∂(networkLaw hβ).toMeasure) =
      (networkLaw hβ).toMeasure.real s * (β * readings (freeState β) (bondValue 2 e)) :=
  blue_setIntegral_count hβ (networkLaw_stationary hβ) (networkLaw_blue hβ)
    (fun _ => Eventually.of_forall fun _ => rfl) hs hi e

theorem networkLaw_blue_mean (hβ : 0 ≤ β) (hs : MeasurableSet s)
    (hi : ∀ a : Site, shiftNetwork a ⁻¹' s =ᵐ[(networkLaw hβ).toMeasure] s)
    (hp : 0 < (networkLaw hβ).toMeasure.real s) (e : LatticeBond) :
    (∫ ω in s, (count (readCounts .blue ω.1) e : ℝ) ∂(networkLaw hβ).toMeasure) /
        (networkLaw hβ).toMeasure.real s = β * readings (freeState β) (bondValue 2 e) := by
  rw [networkLaw_blue_count hβ hs hi,mul_div_cancel_left₀ _ hp.ne']

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end

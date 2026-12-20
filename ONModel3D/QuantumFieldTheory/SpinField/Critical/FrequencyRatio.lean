module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Slice

/-! Simultaneously replace coordinates of two independent Haar
frequencies. Exchanging each chosen coordinate preserves the pair law,
so all slice comparisons hold outside one product-null set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

abbrev frequencyHaar := torusHaar (Fin 3)

def frequencyRatio (p q : FrequencyTorus) : ℝ := ∏ i, angleRatio (p i) (q i)

theorem frequencyRatio_nonneg (p q : FrequencyTorus) : 0 ≤ frequencyRatio p q :=
  Finset.prod_nonneg fun _ _ => angleRatio_nonneg _ _

private def splice (S : Finset (Fin 3)) (p q : FrequencyTorus) : FrequencyTorus :=
  fun i => if i ∈ S then q i else p i

private theorem exchange_preserving (S : Finset (Fin 3)) :
    MeasurePreserving (fun z : FrequencyTorus × FrequencyTorus =>
      (splice S z.1 z.2,splice S z.2 z.1))
      (frequencyHaar.prod frequencyHaar) (frequencyHaar.prod frequencyHaar) := by
  let U (i : Fin 3) (z : UnitAddCircle × UnitAddCircle) := if i ∈ S then z.swap else z
  have he := measurePreserving_arrowProdEquivProdArrow UnitAddCircle UnitAddCircle (Fin 3)
    (fun _ => phaseHaar) (fun _ => phaseHaar)
  have hu (i) : MeasurePreserving (U i) (phaseHaar.prod phaseHaar)
      (phaseHaar.prod phaseHaar) := by
    by_cases h : i ∈ S
    · simpa only [U,ite_eq_left h] using Measure.measurePreserving_swap
        (μ := phaseHaar) (ν := phaseHaar)
    · rw [show U i = id from funext fun z => ite_eq_right h]
      exact MeasurePreserving.id _
  have h := he.comp ((measurePreserving_pi _ _ hu).comp he.symm)
  let e := MeasurableEquiv.arrowProdEquivProdArrow UnitAddCircle UnitAddCircle (Fin 3)
  have heq (z : FrequencyTorus × FrequencyTorus) :
      (splice S z.1 z.2,splice S z.2 z.1) = e (fun i => U i (e.symm z i)) := by
    change _ = ((fun i => (U i (z.1 i,z.2 i)).1),(fun i => (U i (z.1 i,z.2 i)).2))
    ext i <;> by_cases hi : i ∈ S <;> simp [U,splice,hi]
  rw [funext heq]
  exact h

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {ρ : ProbabilityMeasure FrequencyTorus}

private theorem compare_splice (hρ : RepresentsSpinCorrelation ν ρ)
    (hr : IsReflectionPositiveState ν.toMeasure) (hs : IsSpinSymmetric ν) (S : Finset (Fin 3)) :
    ∀ᵐ z ∂frequencyHaar.prod frequencyHaar,
      torusDensity ρ z.1 ≤ torusDensity ρ (splice S z.1 z.2) *
        ∏ i ∈ S, angleRatio (z.1 i) (z.2 i) := by
  induction S using Finset.induction_on with
  | empty =>
    have he (p q) : splice ∅ p q = p := by ext; simp [splice]
    simp [he]
  | @insert i s hi ih =>
    have hev : MeasurePreserving (fun p : FrequencyTorus => p i) frequencyHaar phaseHaar :=
      measurePreserving_eval (fun _ => phaseHaar) i
    have hm := ((MeasurePreserving.id frequencyHaar).prod hev).comp (exchange_preserving s)
    filter_upwards [ih,hm.quasiMeasurePreserving.tendsto_ae.eventually
      (hρ.compare_axis hr hs i)] with z hz h
    change torusDensity ρ (splice s z.1 z.2) ≤
      torusDensity ρ (Function.update (splice s z.1 z.2) i (splice s z.2 z.1 i)) *
        angleRatio (splice s z.1 z.2 i) (splice s z.2 z.1 i) at h
    have hu : Function.update (splice s z.1 z.2) i (z.2 i) = splice (insert i s) z.1 z.2 := by
      funext j
      by_cases hj : j = i <;> simp [splice,hj]
    rw [show splice s z.2 z.1 i = z.2 i by simp [splice,hi],
      show splice s z.1 z.2 i = z.1 i by simp [splice,hi],hu] at h
    rw [Finset.prod_insert hi,← mul_assoc]
    exact hz.trans (mul_le_mul_of_nonneg_right h (Finset.prod_nonneg
      fun _ _ => angleRatio_nonneg _ _))

theorem RepresentsSpinCorrelation.compare_ae (hρ : RepresentsSpinCorrelation ν ρ)
    (hr : IsReflectionPositiveState ν.toMeasure) (hs : IsSpinSymmetric ν) :
    ∀ᵐ z ∂frequencyHaar.prod frequencyHaar,
      torusDensity ρ z.1 ≤ torusDensity ρ z.2 * frequencyRatio z.1 z.2 := by
  have he (p q) : splice Finset.univ p q = q := by ext; simp [splice]
  simpa only [he,frequencyRatio] using
    compare_splice hρ hr hs Finset.univ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end

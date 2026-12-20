module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.UniqueMean
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.UniqueSpin
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.PairingLaw
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.LabelStepOrbitEvent

/-! The two-point connection estimate and decay of the box mean rule out
exactly one infinite orbit. This does not exclude several infinite orbits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Label

variable {β : ℝ}

theorem networkLaw_uniqueAt (hβ : 0 ≤ β) (x : Site) :
    (networkLaw hβ).toMeasure.real {ω | UniqueAt ω x} =
      (networkLaw hβ).toMeasure.real {ω | UniqueAt ω 0} := by
  have he : shiftNetwork x ⁻¹' {ω | UniqueAt ω 0} = {ω | UniqueAt ω x} := by
    ext ω
    simp only [Set.mem_preimage,Set.mem_ofPred_eq,uniqueAt_shift,add_zero]
  rw [← he]
  exact (networkLaw_stationary hβ x).measureReal_preimage (measurableSet_uniqueAt 0).nullMeasurableSet

theorem networkLaw_singleInfinite_null_of_liminf (hβ : 0 ≤ β)
    (hc : ∀ x y : Site, x ≠ y →
      (networkLaw hβ).toMeasure.real {ω | Connected ω x y} ≤
        2 * spinTwoPoint (plusState β) (y-x) * spinTwoPoint (freeState β) (y-x))
    (hg : liminf (fun r => pairAverage (spinTwoPoint (freeState β)) (box r)) atTop = 0) :
    (networkLaw hβ).toMeasure {ω | SingleInfinite ω} = 0 := by
  let A := fun x => {ω | UniqueAt ω x}
  have h (x y : Site) (hxy : x ≠ y) :
      (networkLaw hβ).toMeasure.real (A x ∩ A y) ≤ 2 * spinTwoPoint (freeState β) (y-x) := by
    have hs : A x ∩ A y ⊆ {ω | Connected ω x y} :=
      fun _ hw => UniqueAt.connected hw.1 hw.2
    exact (measureReal_mono hs).trans ((hc x y hxy).trans (product_twoPoint_le_free hβ _))
  have hz (x : Site) : (networkLaw hβ).toMeasure (A x) = 0 :=
    measure_eq_zero_of_liminf_pairAverage measurableSet_uniqueAt (networkLaw_uniqueAt hβ)
      (spinTwoPoint_zero _) (fun z => (le_abs_self _).trans (abs_spinTwoPoint_le_one _ z)) h hg x
  refine measure_mono_null ?_ (measure_iUnion_null hz)
  intro ω hω
  obtain ⟨x,hx⟩ := SingleInfinite.exists_uniqueAt hω
  exact Set.mem_iUnion.mpr ⟨x,hx⟩

theorem networkLaw_singleInfinite_null (hβ : 0 ≤ β) (hm : spontaneousMagnetization 2 β = 0)
    (hc : ∀ x y : Site, x ≠ y →
      (networkLaw hβ).toMeasure.real {ω | Connected ω x y} ≤
        2 * spinTwoPoint (plusState β) (y-x) * spinTwoPoint (freeState β) (y-x)) :
    (networkLaw hβ).toMeasure {ω | SingleInfinite ω} = 0 :=
  networkLaw_singleInfinite_null_of_liminf hβ hc (tendsto_free_pairAverage hβ hm).liminf_eq

theorem networkLaw_ae_multiple_of_infinite (hβ : 0 ≤ β) (hm : spontaneousMagnetization 2 β = 0)
    (hc : ∀ x y : Site, x ≠ y →
      (networkLaw hβ).toMeasure.real {ω | Connected ω x y} ≤
        2 * spinTwoPoint (plusState β) (y-x) * spinTwoPoint (freeState β) (y-x)) :
    ∀ᵐ ω ∂(networkLaw hβ).toMeasure, ∀ p, InfiniteOrbit ω p → MultipleInfinite ω := by
  have hs : ∀ᵐ ω ∂(networkLaw hβ).toMeasure, ¬SingleInfinite ω := by
    rw [ae_iff]
    simpa only [not_not] using networkLaw_singleInfinite_null hβ hm hc
  exact hs.mono fun _ hω _ hp => hp.multiple_of_not_single hω

end Label

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current
end

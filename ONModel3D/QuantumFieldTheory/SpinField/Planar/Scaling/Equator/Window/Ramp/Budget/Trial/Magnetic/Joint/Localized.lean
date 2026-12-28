module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Local
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! # Inner-wall and trial estimates with exterior history retained -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Joint

open LayerBridge.Surface (InRegion)
open LayerBridge.Exterior (read continuous_read)

variable {ν : Channel.State} {U J T Q : Finset Site} {D E : Finset White.Tag}
    {A B : Finset Tag} (h : Separated T D E A B) (hν : InRegion betaChi U ν)
    (hJ : J ⊆ U) (ht : T ⊆ U \ J) (hn : neighborhood T \ T ⊆ J)
    (X : ℝ) (p : Sample) (hq : Q ⊆ T)

include h hν hJ ht hn hq

theorem Separated.reading_eq :
    reading ν X U J E B p Q = reading ν X U J D A p Q := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [reading,reading,integral_map_of_stronglyMeasurable
    (continuous_read Q).measurable f.continuous.stronglyMeasurable,
    integral_map_of_stronglyMeasurable (continuous_read Q).measurable f.continuous.stronglyMeasurable]
  exact h.mean hν hJ ht hn X p (f.continuous.comp (continuous_read Q)) fun σ τ he =>
    congrArg f (funext fun x => he _ (hq x.property))

theorem Separated.next_eq :
    nextDensity ν X U J E B p Q =ᵐ[reference 2 Q] nextDensity ν X U J D A p Q := by
  have he := h.reading_eq hν hJ ht hn X p hq
  rw [Magnetic.reading_eq ν X E B p (hq.trans ht),Magnetic.reading_eq ν X D A p (hq.trans ht)]
    at he
  have hm := (withDensity_eq_iff_of_sigmaFinite
    (nextDensity_continuous ν X U J E B p Q).measurable.ennreal_ofReal.aemeasurable
    (nextDensity_continuous ν X U J D A p Q).measurable.ennreal_ofReal.aemeasurable).mp he
  filter_upwards [hm] with x hx
  exact (ENNReal.ofReal_eq_ofReal_iff (nextDensity_pos ..).le (nextDensity_pos ..).le).mp hx

theorem localized {j : Tag} (hj : j.2.1 ⊆ T) {v : ℝ}
    (hp : p ∉ bad ν X U J D A j Q v) :
    (∫ x, |nextDensity ν X U J E B p Q x - nextDensity ν X U J ∅ ∅ p Q x| ∂reference 2 Q) ≤ v ∧
    ∀ i, (prediction ν X U J E B p j i - prediction ν X U J ∅ ∅ p j i) ^ 2 ≤ v := by
  obtain ⟨hw,hs⟩ := perturbation ν X U J D A p j Q v hp
  refine ⟨le_trans (le_of_eq (integral_congr_ae ?_)) hw,fun i => ?_⟩
  · filter_upwards [h.next_eq hν hJ ht hn X p hq] with x hx
    rw [hx]
  · rw [h.prediction_eq hν hJ ht hn X p hj i]
    exact hs i

end Joint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end

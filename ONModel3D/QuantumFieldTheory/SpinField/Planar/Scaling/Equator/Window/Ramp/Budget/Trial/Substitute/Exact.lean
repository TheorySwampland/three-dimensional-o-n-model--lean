module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Marginal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Mean
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The posterior without noisy records equals the genuine
local update on angle patterns and clipped trial measurements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

open MeasureTheory StatisticalMechanics Finset
open NonGaussian (betaChi)
open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Sample Tag On fill)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {ν : Channel.State} {J W P Z U L : Finset Site} {D : Finset White.Tag}
    {A : Finset Tag} {X : ℝ}


open LayerBridge.Surface (InRegion)
variable {η : Channel.State} {T : Finset Site} {f g : Channel.Field → ℝ}

open LayerBridge.Exterior (continuous_read)
variable {Q : Finset Site} {j : Tag}

theorem plain_reading (hη : InRegion betaChi U η) (hL : L ⊆ U)
    (ht : T ⊆ U \ L) (hn : neighborhood T \ T ⊆ L) (X : ℝ) (p : Sample)
    (hq : Q ⊆ T) :
    Magnetic.reading η X U L ∅ ∅ p Q =
      (updateLaw betaChi T p.1.1).toMeasure.map (read Q) := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
  rw [Magnetic.reading, integral_map_of_stronglyMeasurable (continuous_read Q).measurable
    F.continuous.stronglyMeasurable,
    integral_map_of_stronglyMeasurable (continuous_read Q).measurable
      F.continuous.stronglyMeasurable]
  apply plain_mean hη hL ht hn X p (F.continuous.comp (continuous_read Q))
  intro σ τ h
  exact congrArg F (funext fun x => h x.val (hq x.property))

theorem plain_density (hη : InRegion betaChi U η) (hL : L ⊆ U)
    (ht : T ⊆ U \ L) (hn : neighborhood T \ T ⊆ L) (X : ℝ) (p : Sample)
    (hq : Q ⊆ T) :
    Magnetic.nextDensity η X U L ∅ ∅ p Q =
      windowDensity 2 Q (betaChi, updateLaw betaChi T p.1.1) := by
  have h := (Magnetic.reading_eq η X ∅ ∅ p (hq.trans ht)).symm.trans
    ((plain_reading hη hL ht hn X p hq).trans
      (marginal_eq_withDensity (LayerBridge.Exterior.updates_kernel betaChi hq p.1.1).window))
  have hu := Magnetic.nextDensity_continuous η X U L ∅ ∅ p Q
  have hv := (windowDensity 2 Q (betaChi, updateLaw betaChi T p.1.1)).continuous
  have he := (withDensity_eq_iff_of_sigmaFinite hu.measurable.ennreal_ofReal.aemeasurable
    hv.measurable.ennreal_ofReal.aemeasurable).mp h
  have : (reference 2 Q).IsOpenPosMeasure :=
    Measure.pi.isOpenPosMeasure fun _ : ↥Q => sphereLaw 2
  apply Measure.eq_of_ae_eq (μ := reference 2 Q) _ hu hv
  filter_upwards [he] with y hy
  simpa only [ENNReal.toReal_ofReal (Magnetic.nextDensity_pos ..).le,
    ENNReal.toReal_ofReal (windowDensity_pos ..).le] using congrArg ENNReal.toReal hy

theorem plain_prediction (hη : InRegion betaChi U η) (hL : L ⊆ U)
    (ht : T ⊆ U \ L) (hn : neighborhood T \ T ⊆ L) (X : ℝ) (p : Sample)
    (hj : j.2.1 ⊆ T) :
    Magnetic.prediction η X U L ∅ ∅ p j =
      Relay.bare betaChi T j.2.1 j.2.2 p.1.1 := by
  funext i
  unfold Magnetic.prediction Relay.bare
  apply plain_mean hη hL ht hn X p
    ((Relay.continuous_clipped i).comp (Relay.continuous_reading j.2.1 j.2.2))
  intro σ τ h
  dsimp only [Function.comp_apply]
  rw [Relay.reading_congr (F := j.2.1) (σ := σ) (τ := τ) (fun _ hx => h _ (hj hx))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end

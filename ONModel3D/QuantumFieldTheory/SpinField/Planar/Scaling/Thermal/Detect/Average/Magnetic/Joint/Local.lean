module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Localized
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Joint.Bad
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Joint.Bayes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.Region
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! Localizing a thermal report to one component separated by pinned spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Magnetic

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Trial Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Joint
open Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint

open LayerBridge.Surface (InRegion)

namespace Separated
open Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Separated

variable {ν : Channel.State} {U J T : Finset Site} {D E : Finset White.Tag}
    {A B : Finset Tag} (h : Separated T D E A B) (hν : LayerBridge.Surface.InRegion β U ν)
    (hJ : J ⊆ U) (ht : T ⊆ U \ J) (hn : neighborhood T \ T ⊆ J)
    (X : ℝ) (p : Sample)

include h hν hJ ht hn

theorem unnormalized {f : Channel.Field → ℝ} (hf : Continuous f)
    (hs : ∀ σ τ, (∀ x ∈ T, σ x = τ x) → f σ = f τ) :
    ratio β ν X U J E B p * (∫ σ, f σ ∂(state β ν X U J E B p).toMeasure) =
      ratio β ν X U J D A p * (∫ σ, f σ ∂(state β ν X U J D A p).toMeasure) *
        ratio β ν X U J (E \ D) (B \ A) p := by
  have hi : Continuous fun σ => f σ * Joint.likelihood X D A σ (output p) :=
    hf.mul (continuous_likelihood ..)
  have he : ∀ σ τ, (∀ x ∈ T, σ x = τ x) →
      f σ * Joint.likelihood X D A σ (output p) = f τ * Joint.likelihood X D A τ (output p) :=
    fun σ τ hx => congrArg₂ (· * ·) (hs _ _ hx) (h.inside X _ σ τ hx)
  rw [ratio_average ν X U J E B p hf,ratio_average ν X U J D A p hf,
    ratio_eq ν X U J (E \ D) (B \ A) p,Substitute.plain_mean hν hJ ht hn X p hi he]
  refine Eq.trans ?_ (Substitute.plain_product hν hJ ht hn X p hi he
    (continuous_likelihood ..) (h.outside X (output p)))
  exact integral_congr_ae (.of_forall fun σ => by
    simp only [h.split X σ (output p),mul_assoc])

theorem ratio_eq_mul :
    ratio β ν X U J E B p = ratio β ν X U J D A p * ratio β ν X U J (E \ D) (B \ A) p := by
  simpa only [integral_const,probReal_univ,one_smul,mul_one] using
    (Separated.unnormalized h) hν hJ ht hn X p (continuous_const (y := (1:ℝ))) (by intros; rfl)

theorem mean {f : Channel.Field → ℝ} (hf : Continuous f)
    (hs : ∀ σ τ, (∀ x ∈ T, σ x = τ x) → f σ = f τ) :
    (∫ σ, f σ ∂(state β ν X U J E B p).toMeasure) =
      ∫ σ, f σ ∂(state β ν X U J D A p).toMeasure := by
  apply mul_left_cancel₀ (ratio_pos (β := β) ν X U J E B p).ne'
  rw [(Separated.unnormalized h) hν hJ ht hn X p hf hs,(Separated.ratio_eq_mul h) hν hJ ht hn X p]
  ac_rfl

theorem prediction_eq {j : Tag} (hj : j.2.1 ⊆ T) (i : Fin 2) :
    prediction β ν X U J E B p j i = prediction β ν X U J D A p j i := by
  exact (Separated.mean h) hν hJ ht hn X p (Signs.Tail.continuous_clipped j i)
    (fun σ τ he => congrArg (fun x => Relay.clipped x i)
      (Relay.reading_congr (σ := σ) (τ := τ) (fun x hx => he x (hj hx)) j.2.2))

end Separated

end Joint

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Joint
open Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint

open LayerBridge.Surface (InRegion)
open LayerBridge.Exterior (read continuous_read)

variable {ν : Channel.State} {U J T Q : Finset Site} {D E : Finset White.Tag}
    {A B : Finset Tag} (h : Separated T D E A B) (hν : LayerBridge.Surface.InRegion β U ν)
    (hJ : J ⊆ U) (ht : T ⊆ U \ J) (hn : neighborhood T \ T ⊆ J)
    (X : ℝ) (p : Sample) (hq : Q ⊆ T)

include h hν hJ ht hn hq

theorem Separated.reading_eq :
    reading β ν X U J E B p Q = reading β ν X U J D A p Q := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [reading,reading,integral_map_of_stronglyMeasurable
    (LayerBridge.Exterior.continuous_read Q).measurable f.continuous.stronglyMeasurable,
    integral_map_of_stronglyMeasurable (LayerBridge.Exterior.continuous_read Q).measurable f.continuous.stronglyMeasurable]
  exact (Separated.mean h) hν hJ ht hn X p (f.continuous.comp (LayerBridge.Exterior.continuous_read Q)) fun σ τ he =>
    congrArg f (funext fun x => he _ (hq x.property))

theorem Separated.next_eq :
    nextDensity β ν X U J E B p Q =ᵐ[reference 2 Q] nextDensity β ν X U J D A p Q := by
  have he := (Separated.reading_eq h) hν hJ ht hn X p hq
  rw [Magnetic.reading_eq ν X E B p (hq.trans ht),Magnetic.reading_eq ν X D A p (hq.trans ht)]
    at he
  have hm := (withDensity_eq_iff_of_sigmaFinite
    (nextDensity_continuous ν X U J E B p Q).measurable.ennreal_ofReal.aemeasurable
    (nextDensity_continuous ν X U J D A p Q).measurable.ennreal_ofReal.aemeasurable).mp he
  filter_upwards [hm] with x hx
  exact (ENNReal.ofReal_eq_ofReal_iff (nextDensity_pos ..).le (nextDensity_pos ..).le).mp hx

theorem localized {j : Tag} (hj : j.2.1 ⊆ T) {v : ℝ}
    (hp : p ∉ bad β ν X U J D A j Q v) :
    (∫ x, |nextDensity β ν X U J E B p Q x - nextDensity β ν X U J ∅ ∅ p Q x| ∂reference 2 Q) ≤ v ∧
    ∀ i, (prediction β ν X U J E B p j i - prediction β ν X U J ∅ ∅ p j i) ^ 2 ≤ v := by
  obtain ⟨hw,hs⟩ := perturbation ν X U J D A p j Q v hp
  refine ⟨le_trans (le_of_eq (integral_congr_ae ?_)) hw,fun i => ?_⟩
  · filter_upwards [(Separated.next_eq h) hν hJ ht hn X p hq] with x hx
    rw [hx]
  · rw [(Separated.prediction_eq h) hν hJ ht hn X p hj i]
    exact hs i

end Joint

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Magnetic
end

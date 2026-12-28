module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Weight
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith

/-! Averaging the remaining flag term avoids any pointwise lower
bound on the posterior probability of a good input. -/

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

private theorem integral_le_of_lintegral {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Measurable f) (hf' : ∀ x, 0 ≤ f x)
    (hg : Integrable g μ) (hg' : ∀ x, 0 ≤ g x)
    (h : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂μ) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ ∫ x, g x ∂μ := by
  have h₀ := ae_of_all μ hf'
  have h₁ := ae_of_all μ hg'
  have ht := (lintegral_ofReal_ne_top_iff_integrable hg.aestronglyMeasurable h₁).mpr hg
  have hs := ne_top_of_le_ne_top ht h
  have hi := (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable h₀).mp hs
  rw [integral_eq_lintegral_of_nonneg_ae h₀ hi.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae h₁ hg.aestronglyMeasurable]
  exact ⟨hi, ENNReal.toReal_mono ht h⟩

namespace Exclusion

variable {E : Set Sample} (e : Exclusion L Z D A E)
include e

/-- Even when a conditional good mass is tiny, its averaged information
cost is controlled by the unconditional bad mass. -/
theorem flag (h : History ν U L Z D A) (h' : History ν U (L ∪ P) Z D A) (X : ℝ) :
    let f := fun p => (h'.prior X p).flag (h.prior X p) (good E Z p)
    Integrable f (Magnetic.law ν X A) ∧
      (∫ p, f p ∂Magnetic.law ν X A) ≤ (Magnetic.law ν X A).real E := by
  intro f
  let e' := e.mono (show L ⊆ L ∪ P from subset_union_left)
  let r := fun p => (h.prior X p).share (good E Z p)
  let u := fun p => -Real.log (r p)
  have hu : Measurable u := (e.good_measurable h X).log.neg
  have hu' : On L D A u := fun p q hs hn hm =>
    congrArg (fun x => -Real.log x) (e.good_uses h X p q hs hn hm)
  have hv : On (L ∪ P) D A u := fun p q hs =>
    hu' p q (fun i hi => hs i (mem_union_left _ hi))
  have hr (p) : r p ∈ Set.Icc (0 : ℝ) 1 := (h.prior X p).share_mem _
  have hf : Measurable f := (e'.good_measurable h' X).mul hu
  have hn (p) : 0 ≤ f p := mul_nonneg ((h'.prior X p).share_mem _).1
    (neg_nonneg.mpr (Real.log_nonpos (hr p).1 (hr p).2))
  obtain ⟨hi, he⟩ := e.probability h X
  rw [← he]
  apply integral_le_of_lintegral hf hn hi (fun p => ((h.prior X p).share_mem _).1)
  change (∫⁻ p, ENNReal.ofReal ((h'.prior X p).share (good E Z p) * u p)
    ∂Magnetic.law ν X A) ≤ _
  rw [e'.weighted_good h' X hu hv, ← e.weighted_good h X hu hu']
  apply lintegral_mono
  intro p
  apply ENNReal.ofReal_le_ofReal
  have he' : r p + (h.prior X p).share (good E Z p)ᶜ = 1 :=
    (h.prior X p).share_add (e.measurable_good p)
  change r p * (-Real.log (r p)) ≤ _
  linarith only [he', Real.self_sub_one_le_mul_log (hr p).1]

end Exclusion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end

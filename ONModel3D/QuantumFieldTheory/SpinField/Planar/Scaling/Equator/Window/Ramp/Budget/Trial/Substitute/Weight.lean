module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Exclusion

/-! A weight depending on the old answers can be evaluated on the
good part of the experiment with either posterior of the true wall. -/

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

namespace Exclusion

variable {E : Set Sample} (e : Exclusion L Z D A E)
include e

theorem good_measurable (h : History ν U L Z D A) (X : ℝ) :
    Measurable (fun p => (h.prior X p).share (good E Z p)) := by
  let F := (fill Z ⁻¹' Eᶜ).indicator (fun p : Sample × Pattern 2 Z => (h.prior X p.1).d p.2)
  have hm : Measurable F := (h.prior_measurable X).indicator
    (Magnetic.measurable_fill Z e.measurable.compl)
  have he (p : Sample) : (h.prior X p).share (good E Z p) =
      ∫ z, F (p,z) ∂reference 2 Z := by
    rw [Prior.share, ← integral_indicator (e.measurable_good p)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : fill Z (p,z) ∈ E <;> simp [good,F,hz]
  simp_rw [he]
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem good_uses (h : History ν U L Z D A) (X : ℝ) :
    On L D A (fun p => (h.prior X p).share (good E Z p)) := by
  intro p q hs hn hm
  dsimp only [Prior.share]
  rw [e.good_on p q hs hn hm]
  exact integral_congr_ae (ae_of_all _ fun z => h.prior_on X z p q hs hn hm)

/-- Conditional integration of a nonnegative weight on the good set.
The weight need not have a fixed bound. -/
theorem weighted_good (h : History ν U L Z D A) (X : ℝ)
    {f : Sample → ℝ} (hf : Measurable f) (hu : On L D A f) :
    (∫⁻ p, ENNReal.ofReal ((h.prior X p).share (good E Z p) * f p) ∂Magnetic.law ν X A) =
      ∫⁻ p in Eᶜ, ENNReal.ofReal (f p) ∂Magnetic.law ν X A := by
  let g := Eᶜ.indicator (fun p => ENNReal.ofReal (f p))
  have hg := hf.ennreal_ofReal.indicator e.measurable.compl
  have hg' : On (L ∪ Z) D A g := by
    intro p q hs hn hm
    have hiff : p ∈ E ↔ q ∈ E := Iff.of_eq (e.uses p q hs hn hm)
    have he := hu p q (fun i hi => hs i (mem_union_left _ hi)) hn hm
    by_cases hx : p ∈ E
    · simp [g,hx,hiff.mp hx]
    simp [g,hx,mt hiff.mpr hx,he]
  rw [← lintegral_indicator e.measurable.compl, h.positive_average X hg hg']
  refine lintegral_congr fun p => ?_
  rw [ENNReal.ofReal_mul ((h.prior X p).share_mem _).1, Prior.share,
    ofReal_integral_eq_lintegral_ofReal (h.prior X p).integrable.restrict
      (ae_of_all _ fun z => ((h.prior X p).pos z).le), ← lintegral_indicator (e.measurable_good p),
    ← lintegral_mul_const _ (((h.prior X p).cont.measurable.ennreal_ofReal).indicator
      (e.measurable_good p))]
  refine lintegral_congr fun z => ?_
  have he := hu (fill Z (p,z)) p (fill_same h.fixed p z) (fun _ _ => rfl) (fun _ _ => rfl)
  by_cases hz : fill Z (p,z) ∈ E <;> simp [good,hz,he,mul_comm]

end Exclusion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end

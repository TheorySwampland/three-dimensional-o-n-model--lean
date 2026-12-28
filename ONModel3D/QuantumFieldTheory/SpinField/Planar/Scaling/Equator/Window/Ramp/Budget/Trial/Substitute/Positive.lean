module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.History

/-! Posterior averaging for nonnegative tests, including likelihood
ratios that need an integrability proof. -/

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

namespace History

variable (h : History ν U L Z D A)
include h

/-- The nonnegative version allows costs that have not been shown
integrable yet, including likelihood ratios and the cost of a flag. -/
theorem positive_average (X : ℝ) {f : Sample → ℝ≥0∞} (hf : Measurable f)
    (hu : On (L ∪ Z) D A f) :
    (∫⁻ p, f p ∂Magnetic.law ν X A) =
      ∫⁻ p, ∫⁻ z, f (fill Z (p,z)) * ENNReal.ofReal ((h.prior X p).d z)
        ∂reference 2 Z ∂Magnetic.law ν X A := by
  let g := fun p => f p * ENNReal.ofReal (Magnetic.density ν X U (L ∪ Z) D A p)
  have hg : Measurable g := hf.mul (Magnetic.measurable_density ..).ennreal_ofReal
  let t := fun p => ∫⁻ z, f (fill Z (p,z)) * ENNReal.ofReal ((h.prior X p).d z)
      ∂reference 2 Z
  have ht : Measurable t :=
    ((hf.comp (Magnetic.measurable_fill Z)).mul
      (h.prior_measurable X).ennreal_ofReal).lintegral_prod_right'
  have ht' : On L D A t := by
    intro p q hs hn hm
    apply lintegral_congr
    intro z
    exact congrArg₂ (· * ·) (hu _ _ (fill_union hs z) hn hm)
      (congrArg ENNReal.ofReal (h.prior_on X z p q hs hn hm))
  have hr := Magnetic.refresh_fill Z
  rw [Magnetic.observed X h.window h.enlarged h.white h.trial hf hu,
    Magnetic.observed X h.window h.inside h.white h.trial ht ht',
    ← hr.lintegral_comp hg,
    lintegral_prod (fun v => g (fill Z v)) (hg.comp hr.measurable).aemeasurable]
  refine lintegral_congr fun p => ?_
  dsimp only [t]
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  dsimp only [g]
  rw [mul_assoc, ← ENNReal.ofReal_mul ((h.prior X p).pos z).le,
    prior_eq, Magnetic.nextDensity, div_mul_cancel₀ _ (Magnetic.density_pos ..).ne']

/-- A posterior likelihood can be replaced inside an exponential
test by any normalized density depending on the previous record. -/
theorem normalized (X : ℝ) {f : Sample → ℝ≥0∞} (hf : Measurable f)
    (hu : On (L ∪ Z) D A f) {g : Sample → ℝ≥0∞}
    (r : Sample → Prior (reference 2 Z))
    (h₀ : ∀ p z, f (fill Z (p,z)) * ENNReal.ofReal ((h.prior X p).d z) =
        g p * ENNReal.ofReal ((r p).d z)) :
    (∫⁻ p, f p ∂Magnetic.law ν X A) = ∫⁻ p, g p ∂Magnetic.law ν X A := by
  rw [h.positive_average X hf hu]
  refine lintegral_congr fun p => ?_
  simp_rw [h₀ p]
  rw [lintegral_const_mul _ (r p).cont.measurable.ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal (r p).integrable
      (ae_of_all _ fun z => ((r p).pos z).le), (r p).mass, ENNReal.ofReal_one, mul_one]

end History

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end

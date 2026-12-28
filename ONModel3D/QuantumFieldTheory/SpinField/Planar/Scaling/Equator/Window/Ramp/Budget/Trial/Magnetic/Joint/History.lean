module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Risk

/-! # The distribution of a local history in the full experiment

Inactive exterior tags drop out under the actual law. Conditional on
the true record, the inner sign and Gaussian coordinates have density
`ratio` relative to the fixed product law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Joint

variable {ν : Channel.State} {U J : Finset Site} {D : Finset White.Tag}
    {A B : Finset Tag}

theorem attach_preserving :
    MeasurePreserving (fun p : Channel.Field × Output => attach p.1 p.2)
      (White.spins.prod referenceLaw) base :=
  (measurePreserving_prodAssoc White.spins White.noise bits).symm _

theorem history (X : ℝ) (hν : ResamplesWindow betaChi U ν) (hJ : J ⊆ U)
    (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U) (hab : A ⊆ B)
    {f : Sample → ℝ≥0∞} (hf : Measurable f) (hu : On J D A f) :
    (∫⁻ p, f p ∂law ν X B) =
      ∫⁻ σ, ENNReal.ofReal (density ν X U J ∅ ∅ (blank σ)) *
        (∫⁻ y, f (attach σ y) * ENNReal.ofReal (ratio ν X U J D A (attach σ y))
          ∂referenceLaw) ∂White.spins := by
  have hg : Measurable fun p => f p * ENNReal.ofReal (density ν X U J D A p) :=
    hf.mul (measurable_density ..).ennreal_ofReal
  have hk : Measurable fun t : Channel.Field × Output =>
      f (attach t.1 t.2) * ENNReal.ofReal (density ν X U J D A (attach t.1 t.2)) :=
    hg.comp attach_preserving.measurable
  rw [forget ν X hab hf (fun p q he hb => hu p q
    (fun i _ => by rw [he]) (fun i _ => by rw [he]) hb),
    observed X hν hJ hd ha hf hu,← attach_preserving.lintegral_comp hg,
    lintegral_prod _ hk.aemeasurable]
  apply lintegral_congr
  intro σ
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y => ?_
  rw [mul_left_comm,← ENNReal.ofReal_mul (density_pos ..).le]
  have he : density ν X U J ∅ ∅ (blank σ) = density ν X U J ∅ ∅ (attach σ y) :=
    (density_blank ν X U J (attach σ y)).symm
  rw [he,ratio,mul_div_cancel₀ _ (density_pos ..).ne']

theorem density_mass (X : ℝ) (hν : ResamplesWindow betaChi U ν) (hJ : J ⊆ U) :
    (∫⁻ σ, ENNReal.ofReal (density ν X U J ∅ ∅ (blank σ)) ∂White.spins) = 1 := by
  have h := history X hν hJ (D := ∅) (by simp) (A := ∅) (by simp)
    (Subset.refl _) (f := fun _ => 1) measurable_const (fun _ _ _ _ _ => rfl)
  simp only [ratio,div_self (density_pos ..).ne',ENNReal.ofReal_one,lintegral_const,
    measure_univ,mul_one] at h
  exact h.symm

end Joint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end

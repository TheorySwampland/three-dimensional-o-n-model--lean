module

public import UniqueCFT.Entropy.Loop.Corner.AllCompare
public import UniqueCFT.Entropy.Loop.ForceWork

/-! Read the pressure on the circular part at a fixed polar angle.
The adjacent straight ray has its own arclength coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Radial.Arc

open MeasureTheory Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder

def p (S : Finset Sweep.Site → ℝ) (r L θ : ℝ) :=
  TwoSided.pressure S (left r L) (-point r L (rise r θ))

def c (S : Finset Sweep.Site → ℝ) (r L : ℝ) :=
  ∫ x in Ioi (0 : ℝ), TwoSided.pressure S (left r L) (x : ℂ)

theorem integrable {S : Finset Sweep.Site → ℝ} {M : ℝ} (hs : StripEntropy S M) (r L : ℝ) :
    IntegrableOn (p S r L) (Icc 0 L) := by
  have hm : Measurable (p S r L) :=
    TwoSided.measurable_pressure S (measurable_left measurable_const measurable_const)
      (measurable_point measurable_const measurable_const
        (measurable_rise measurable_const measurable_id')).neg
  exact Integrable.of_bound hm.aestronglyMeasurable M (.of_forall fun θ => by
    rw [Real.norm_eq_abs]
    exact TwoSided.pressure_bound hs.site _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Radial.Arc
end

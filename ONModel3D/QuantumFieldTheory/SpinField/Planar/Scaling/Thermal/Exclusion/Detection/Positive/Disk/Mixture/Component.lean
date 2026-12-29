module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Mixture.Atom

/-! Compare the true contribution of one reported outcome with
the product of its two conditional predictions on the observed plane.
The finite-measure relative entropy includes the mass correction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs.Mixture

open Split (Mask Core Base Outer Rim separate paste)
open CenterPlane (observed observed_le)
open scoped ENNReal

variable (S : Mask h)

namespace Report

open InformationTheory

variable (A : Report)

def original := bias A.value

def predicted := (redrawn S).withDensity (fun σ => ENNReal.ofReal (A.atom S σ))

instance : IsFiniteMeasure A.original :=
  isFiniteMeasure_withDensity_ofReal A.integrable.2

instance : IsFiniteMeasure (A.predicted S) :=
  isFiniteMeasure_withDensity_ofReal (A.atom_integrable S).2

def information : ℝ≥0∞ :=
  klDiv (A.original.trim (observed_le 2 (plane 0)))
    ((A.predicted S).trim (observed_le 2 (plane 0)))

theorem true_mass {s : Set Angle} (hs : MeasurableSet s) :
    A.original.real s = ∫ σ in s, A.value σ ∂vacuum := by
  rw [measureReal_def,original,bias,withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal A.integrable.restrict (ae_restrict_of_ae A.nonneg),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_restrict_of_ae A.nonneg))]

theorem predicted_mass {s : Set Angle} (hs : MeasurableSet s) :
    (A.predicted S).real s = ∫ σ in s, A.atom S σ ∂redrawn S := by
  rw [measureReal_def,predicted,withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal (A.atom_integrable S).restrict
      (ae_restrict_of_ae (A.atom_nonneg S)),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_restrict_of_ae (A.atom_nonneg S)))]

theorem compare {s : Set Angle} (hs : MeasurableSet[observed 2 (plane 0)] s)
    (hi : A.information S ≠ ∞) :
    (∫ σ in s, A.value σ ∂vacuum) ≤ (A.information S).toReal +
      Real.exp 1 * (∫ σ in s, A.atom S σ ∂redrawn S) := by
  rw [← A.true_mass hs.1,← A.predicted_mass S hs.1]
  have h := @event_cost _ (observed 2 (plane 0)) _ _ _ _ hi s 1
  simp only [one_mul,measureReal_def,trim_measurableSet_eq _ hs] at h
  exact h

end Report
end Gibbs.Mixture

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end

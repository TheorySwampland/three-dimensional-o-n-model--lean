module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Mixture.Report

/-! One summand of the finite mixture contributes at most the
uniform redraw probability to the mass of a plane event. -/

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

variable (A : Report)

/-- One product of single-side posterior probabilities, divided by
the common rim probability. At a zero denominator its value is zero. -/
def atom := A.posterior (square h) * A.share S

theorem atom_nonneg : 0 ≤ᵐ[redrawn S] A.atom S :=
  (equivalent S).2.ae_le (by
    filter_upwards [A.pos (square h),A.share_nonneg S] with σ hv hw
    exact mul_nonneg hv hw)

theorem atom_bound : A.atom S ≤ᵐ[redrawn S] A.share S :=
  (equivalent S).2.ae_le (by
    filter_upwards [A.upper (square h),A.share_nonneg S] with σ hv hw
    exact mul_le_of_le_one_left hw hv)

theorem atom_integrable : Integrable (A.atom S) (redrawn S) := by
  have hm : Measurable (A.atom S) := ((A.measured _).mono (observed_le _ _) le_rfl).mul
    ((A.share_measured S).mono (observed_le _ _) le_rfl)
  have hi := transfers S (A.share_measured S) (A.share_integrable S)
  refine hi.mono' hm.aestronglyMeasurable ?_
  filter_upwards [A.atom_nonneg S,A.atom_bound S] with σ hs hh
  rw [Real.norm_of_nonneg hs]
  exact hh

theorem atom_event {s : Set Angle} (hs : MeasurableSet s)
    {δ : ℝ} (hd : 0 ≤ δ) (hr : ∀ σ, redraw S s σ ≤ δ) :
    (∫ σ in s, A.atom S σ ∂redrawn S) ≤ δ := by
  have hm := A.share_measured S
  have hi := A.share_integrable S
  refine (integral_mono_ae (A.atom_integrable S).restrict (transfers S hm hi).restrict
    (ae_restrict_of_ae (A.atom_bound S))).trans ?_
  rw [weighted S hs hm hi]
  refine (integral_mono_of_nonneg ?_ (hi.mul_const δ) ?_).trans ?_
  · filter_upwards [A.share_nonneg S] with σ hσ
    exact mul_nonneg hσ (integral_nonneg fun _ => sq_nonneg _)
  · filter_upwards [A.share_nonneg S] with σ hσ
    exact mul_le_mul_of_nonneg_left (hr σ) hσ
  rw [integral_mul_const]
  exact mul_le_of_le_one_left hd (A.share_mass S)

end Report
end Gibbs.Mixture

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end

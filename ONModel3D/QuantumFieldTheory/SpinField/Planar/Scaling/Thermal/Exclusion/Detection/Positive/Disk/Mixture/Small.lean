module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Mixture.Excess

/-! When the inner prediction is below the envelope cutoff,
the conditional product pays the cutoff times the uniform redraw
probability. -/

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

variable (A : Report) {t δ : ℝ}

theorem share_event {s : Set Angle} (hs : MeasurableSet s)
    (hd : 0 ≤ δ) (hr : ∀ σ, redraw S s σ ≤ δ) :
    (∫ σ in s, A.share S σ ∂redrawn S) ≤ δ := by
  have hi := A.share_integrable S
  rw [weighted S hs (A.share_measured S) hi]
  refine (integral_mono_of_nonneg ?_ (hi.mul_const δ) ?_).trans ?_
  · filter_upwards [A.share_nonneg S] with σ h
    exact mul_nonneg h (integral_nonneg fun _ => sq_nonneg _)
  · filter_upwards [A.share_nonneg S] with σ h
    exact mul_le_mul_of_nonneg_left (hr σ) h
  rw [integral_mul_const]
  exact mul_le_of_le_one_left hd (A.share_mass S)

theorem small_event {s : Set Angle} (hs : MeasurableSet s) (ht : 0 ≤ t)
    (hd : 0 ≤ δ) (hr : ∀ σ, redraw S s σ ≤ δ) :
    (∫ σ in s \ A.large t h, A.atom S σ ∂redrawn S) ≤ 2*t*δ := by
  have hm : MeasurableSet (s \ A.large t h) := hs.diff (A.large_plane t h).1
  have hi := transfers S (A.share_measured S) (A.share_integrable S)
  have hp : 0 ≤ᵐ[redrawn S] A.share S := (equivalent S).2.ae_le (A.share_nonneg S)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (A.share_event S hs hd hr)
    (by positivity : 0 ≤ 2*t))
  rw [← integral_const_mul]
  refine le_trans ?_ (setIntegral_mono_set (hi.const_mul (2*t)).integrableOn
    (ae_restrict_of_ae (hp.mono fun _ hp => mul_nonneg (by positivity) hp))
    (show s \ A.large t h ≤ᵐ[redrawn S] s from .of_forall fun _ hx => hx.1))
  refine integral_mono_ae (A.atom_integrable S).restrict (hi.const_mul (2*t)).restrict ?_
  filter_upwards [ae_restrict_mem hm,ae_restrict_of_ae hp] with σ hσ hx
  have hu : A.posterior (square h) σ ≤ 2*t := le_of_not_gt hσ.2
  exact mul_le_mul_of_nonneg_right hu hx

end Report
end Gibbs.Mixture

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end

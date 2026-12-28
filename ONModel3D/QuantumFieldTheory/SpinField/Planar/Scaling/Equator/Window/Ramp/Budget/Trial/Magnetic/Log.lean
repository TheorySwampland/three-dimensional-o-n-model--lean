module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Weight
import Mathlib.Tactic.Linarith

/-! # Log likelihoods under larger experiments

The log density changes by a bounded amount when finitely many
magnetic answers are included in the likelihood. The sampling law
can have a different list of active letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

theorem log_integrable (ν : Channel.State) (X : ℝ) (U J : Finset Site)
    (D : Finset White.Tag) (A B : Finset Tag) :
    Integrable (fun p => Real.log (density ν X U J D A p)) (law ν X B) := by
  let l := (1 / 2 : ℝ) ^ A.card
  let r := (3 / 2 : ℝ) ^ A.card
  have hl : 0 < l := by unfold l; positivity
  have hr : 0 < r := by unfold r; positivity
  have hi := (marginal ν X B).integrable_comp_of_integrable
    (White.log_integrable ν X U J D)
  refine (hi.abs.add (integrable_const (|Real.log l| + |Real.log r|))).mono'
    (measurable_density ν X U J D A).log.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  let t := White.density ν X U J D p.1
  let h := density ν X U J D A p
  have ht : 0 < t := White.density_pos ..
  have hh : 0 < h := density_pos ..
  have h₁ : Real.log (t * l) ≤ Real.log h :=
    Real.log_le_log (mul_pos ht hl) (density_bounds ..).1
  have h₂ : Real.log h ≤ Real.log (t * r) :=
    Real.log_le_log hh (density_bounds ..).2
  rw [Real.log_mul ht.ne' hl.ne'] at h₁
  rw [Real.log_mul ht.ne' hr.ne'] at h₂
  change ‖Real.log h‖ ≤ |Real.log t| + (|Real.log l| + |Real.log r|)
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  constructor
  · linarith only [h₁, neg_abs_le (Real.log t), neg_abs_le (Real.log l), abs_nonneg (Real.log r)]
  · linarith only [h₂, le_abs_self (Real.log t), le_abs_self (Real.log r), abs_nonneg (Real.log l)]

theorem log_channel_integrable (ν : Channel.State) (X : ℝ) (B : Finset Tag) (j : Tag) :
    Integrable (fun p => Real.log (channel j p)) (law ν X B) := by
  refine .of_bound (measurable_channel j).log.aestronglyMeasurable
    (|Real.log (1 / 2)| + |Real.log (3 / 2)|) (.of_forall fun p => ?_)
  rw [Real.norm_eq_abs]
  refine abs_le.mpr ⟨?_,?_⟩
  · exact le_trans (by linarith only [neg_abs_le (Real.log (1 / 2)), abs_nonneg (Real.log (3 / 2))])
      (Real.log_le_log (by norm_num) (channel_bound j p).1)
  exact (Real.log_le_log (channel_pos j p) (channel_bound j p).2).trans
    (by linarith only [le_abs_self (Real.log (3 / 2)), abs_nonneg (Real.log (1 / 2))])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end

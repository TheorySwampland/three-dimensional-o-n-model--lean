module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Dilation

/-! The conjugate heat step preserves the original charge and its
norm bound after the two inversions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Selection.Threshold (Fiber)
open ContinuousLinearMap (adjoint)
open scoped InnerProductSpace

namespace Motion

variable {P : Fiber} [CompleteSpace P.E] (S : Motion P) {t : ℝ}

/-- The single inversion exchanges the two labels. -/
structure Charge (χ ψ : P.Charge) : Prop where
  scale : ∀ t > (0:ℝ), ∀ x, S.L t (P.project χ x) = P.project χ (S.L t x)
  flip : ∀ x, S.J (P.project χ x) = P.project ψ (S.J x)
  time : ∀ x, S.H (P.project ψ x) = P.project ψ (S.H x)

theorem mirror_norm (v : P.E) : ‖S.J v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← S.J.adjoint_inner_left,S.mirror,S.twice,
    real_inner_self_eq_norm_sq]

theorem scale_norm (ht : 0 < t) (v : P.E) : ‖S.L t v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← ContinuousLinearMap.adjoint_inner_left,S.dual _ ht,
    S.product _ (inv_pos.mpr ht) _ ht,inv_mul_cancel₀ ht.ne',S.identity,real_inner_self_eq_norm_sq]

theorem contraction (h : ∀ v, ‖S.H v‖ ≤ ‖v‖) (ht : 0 < t) (v : P.E) :
    ‖S.terminal t v‖ ≤ ‖v‖ := by
  simp only [terminal,ContinuousLinearMap.comp_apply]
  rw [S.scale_norm (by positivity),S.mirror_norm]
  exact (h _).trans_eq (S.mirror_norm _)

variable {S} {χ ψ : P.Charge}

theorem Charge.back (h : S.Charge χ ψ) (x : P.E) :
    S.J (P.project ψ x) = P.project χ (S.J x) := by
  have he := congrArg S.J (h.flip (S.J x))
  rwa [S.twice,S.twice,eq_comm] at he

theorem Charge.commute (h : S.Charge χ ψ) (ht : 0 < t) (x : P.E) :
    S.terminal t (P.project χ x) = P.project χ (S.terminal t x) := by
  simp only [terminal,ContinuousLinearMap.comp_apply]
  rw [h.flip,h.time,h.back,h.scale _ (by positivity)]

end Motion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

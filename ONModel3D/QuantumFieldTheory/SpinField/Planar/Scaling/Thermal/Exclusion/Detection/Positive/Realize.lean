module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Lift
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Realize a positive operator on a finite spin square by nonnegative
continuous finite-rank kernels. The operator and its adjoint converge
strongly along the same sequence with the original norm bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical

open FixedCenter.Large.Projection (lift inner_lift)
open ContinuousLinearMap (adjoint adjoint_inner_left adjoint_comp)
open scoped InnerProductSpace Topology

variable {I : Type} [Fintype I]

/-- Weak cone preservation on continuous tests suffices. -/
def Preserves (T : Plane I →L[ℝ] Plane I) : Prop :=
  ∀ f g : Test I, (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
    0 ≤ ⟪lift f,T (lift g)⟫_ℝ

def Implements (K : Kernel I) (T : Plane I →L[ℝ] Plane I) : Prop :=
  ∀ f : Test I, T (lift f) = lift ⟨K.act f,K.cont_act f.continuous⟩

variable {T : Plane I →L[ℝ] Plane I}

def form (h : Preserves T) : Form I where
  pairing := (innerSL ℝ).bilinearComp lift (T.comp lift)
  positive := h

theorem form_bound (h : Preserves T) : (form h).Controlled ‖T‖ := by
  intro f
  have he : ‖lift f‖^2 = ∫ x, f x * f x ∂prior I :=
    (real_inner_self_eq_norm_sq _).symm.trans (inner_lift f f)
  rw [← he]
  exact (real_inner_le_norm (lift f) (T (lift f))).trans
    ((mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)).trans_eq (by ring))

namespace Smoother

variable (S : Smoother I)

def compressed (T : Plane I →L[ℝ] Plane I) :=
  S.operator.comp (T.comp S.operator)

theorem norm_compressed (T : Plane I →L[ℝ] Plane I) : ‖S.compressed T‖ ≤ ‖T‖ := by
  refine (ContinuousLinearMap.opNorm_comp_le ..).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) S.norm_operator).trans ?_
  exact (ContinuousLinearMap.opNorm_comp_le ..).trans
    (mul_le_of_le_one_right (norm_nonneg _) S.norm_operator)

theorem adjoint_operator : adjoint S.operator = S.operator := by
  apply ContinuousLinearMap.ext
  intro v
  exact ext_inner_right ℝ fun u =>
    (adjoint_inner_left S.operator u v).trans (S.inner v u).symm

theorem adjoint_compressed (T : Plane I →L[ℝ] Plane I) :
    adjoint (S.compressed T) = S.compressed (adjoint T) := by
  rw [compressed,adjoint_comp,adjoint_comp,S.adjoint_operator]
  rfl

theorem implements (h : Preserves T) :
    Implements ((form h).sandwich S) (S.compressed T) := by
  intro f
  change S.operator (T (S.operator (lift f))) = _
  rw [operator_lift]
  refine congrArg lift (ContinuousMap.ext fun x => ?_)
  change ⟪T (lift (S.smooth f)),lift (S.row x)⟫_ℝ = ((form h).sandwich S).act f x
  rw [Form.action,real_inner_comm]
  rfl

theorem strong_compressed {R : ℕ → Smoother I} (h : ∀ f : Test I,
    Tendsto (fun n => (R n).smooth f) atTop (𝓝 f))
    (T : Plane I →L[ℝ] Plane I) (v : Plane I) :
    Tendsto (fun n => (R n).compressed T v) atTop (𝓝 (T v)) :=
  moving h ((T.continuous.tendsto v).comp (strong h v))

end Smoother

theorem realize (h : Preserves T) :
    ∃ (K : ℕ → Kernel I) (U : ℕ → Plane I →L[ℝ] Plane I),
      (∀ n, FiniteRank (K n) ∧ Implements (K n) (U n) ∧ ‖U n‖ ≤ ‖T‖ ∧
        (K n).Bound ‖T‖) ∧
      (∀ v, Tendsto (fun n => U n v) atTop (𝓝 (T v))) ∧
      ∀ v, Tendsto (fun n => adjoint (U n) v) atTop (𝓝 (adjoint T v)) := by
  obtain ⟨S,hs,hlim⟩ := Smoother.sequence I
  refine ⟨fun n => (form h).sandwich (S n),fun n => (S n).compressed T,?_,
    Smoother.strong_compressed hlim T,?_⟩
  · exact fun n => ⟨(hs n).sandwich _,(S n).implements h,(S n).norm_compressed T,
      (form h).bound _ (norm_nonneg _) (form_bound h)⟩
  · intro v
    simp_rw [Smoother.adjoint_compressed]
    exact Smoother.strong_compressed hlim (adjoint T) v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive
end

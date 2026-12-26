module

public import ONModel3D.StatisticalMechanics.Cylinder.Character.Coefficient
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

/-! Compact-group character projection with an operator commuting
with the action. The trace on the right counts the multiplicity
space before tensoring by the carrier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Character

open MeasureTheory Representation
open scoped InnerProductSpace ComplexConjugate

variable {G V : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] {R : Representation ℂ G V}

theorem adjoint (hn : ∀ g x, ‖R g x‖ = ‖x‖) (g : G) : R g⁻¹ = (R g).adjoint := by
  refine LinearMap.ext fun x => ext_inner_left ℂ fun y => ?_
  rw [LinearMap.adjoint_inner_right]
  have hh := (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ) (R g)).mp (hn g) y (R g⁻¹ x)
  rw [← mul_apply_eq_comp, ← map_mul R, mul_inv_cancel, map_one R] at hh
  exact hh.symm

theorem trace_inv (hn : ∀ g x, ‖R g x‖ = ‖x‖) (g : G) :
    LinearMap.trace ℂ _ (R g⁻¹) = conj (LinearMap.trace ℂ _ (R g)) := by
  let b := stdOrthonormalBasis ℂ V
  rw [adjoint hn, LinearMap.trace_eq_matrix_trace ℂ b.toBasis,
    LinearMap.trace_eq_matrix_trace ℂ b.toBasis, LinearMap.toMatrix_adjoint,
    Matrix.trace_conjTranspose]
  rfl

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {U : Representation ℂ G W}

theorem schur (hR : ∀ x, Continuous (fun g => R g x)) (hn : ∀ g x, ‖R g x‖ = ‖x‖)
    (hU : ∀ y, Continuous (fun g => U g y)) (A : Module.End ℂ W)
    (hA : ∀ g, A * U g = U g * A) :
    (∫ g, conj (LinearMap.trace ℂ _ (R g)) * LinearMap.trace ℂ _ (U g * A) ∂haar G) =
      LinearMap.trace ℂ _ (post R U A hA) := by
  simp_rw [← trace_inv hn]
  exact inverse_trace hR hU A hA

theorem rank (hR : ∀ x, Continuous (fun g => R g x)) (hn : ∀ g x, ‖R g x‖ = ‖x‖)
    (hU : ∀ y, Continuous (fun g => U g y)) :
    (∫ g, conj (LinearMap.trace ℂ _ (R g)) * LinearMap.trace ℂ _ (U g) ∂haar G) =
      (Module.finrank ℂ (IntertwiningMap R U) : ℂ) := by
  have := finite R U
  have hA : ∀ g, (1 : Module.End ℂ W) * U g = U g * 1 := fun _ => by rw [one_mul,mul_one]
  have he : post R U 1 hA = 1 := by
    refine LinearMap.ext fun F => IntertwiningMap.ext (LinearMap.ext fun v => ?_)
    rfl
  simpa only [mul_one, he, LinearMap.trace_one] using schur hR hn hU 1 hA

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Character
end

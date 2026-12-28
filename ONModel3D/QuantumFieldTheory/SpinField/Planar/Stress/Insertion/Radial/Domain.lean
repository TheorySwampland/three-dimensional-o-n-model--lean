module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Contraction
public import Mathlib.Analysis.Normed.Operator.Extend

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


/-! Linear combinations of words form a dense domain. The labels and
the lengths need not be constant across a linear combination. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ s t : ℝ}

abbrev Raw := Word →₀ ℝ

def raw (x : Word) : Raw := Finsupp.single x 1

def lin {E : Type*} [AddCommMonoid E] [Module ℝ E] (f : Word → E) : Raw →ₗ[ℝ] E :=
  Finsupp.linearCombination ℝ f

@[simp] theorem lin_raw {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f : Word → E) (x : Word) : lin f (raw x) = f x := by
  rw [lin, raw, Finsupp.linearCombination_single, one_smul]

theorem lin_combine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Word → E) (p : Raw) :
    lin f p = combine (fun i : p.support => i.val) (fun i => p i.val) f := by
  rw [lin, Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.sum_attach p.support,
    combine, Finset.univ_eq_attach]

theorem lin_eq {E : Type*} [AddCommMonoid E] [Module ℝ E] {A B : Raw →ₗ[ℝ] E}
    (h : ∀ x, A (raw x) = B (raw x)) : A = B := by
  apply Finsupp.lhom_ext'
  intro x
  exact LinearMap.ext_ring (h x)

theorem lin_vector (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) :
    lin (vector G Δ) = lift G Δ := by
  apply lin_eq
  intro x
  rw [lin_raw]
  rfl

@[simp] theorem lift_raw (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (x : Word) :
    lift G Δ (raw x) = vector G Δ x := rfl

theorem dense_lift (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) :
    DenseRange (lift G Δ) :=
  UniformSpace.Completion.denseRange_coe.comp
    (wrap G Δ).surjective.denseRange (UniformSpace.Completion.continuous_coe _)

theorem inner_lift_ext {x y : Space G Δ}
    (h : ∀ p : Raw, ⟪x, lift G Δ p⟫_ℝ = ⟪y, lift G Δ p⟫_ℝ) : x = y := by
  have he (w : Space G Δ) : ⟪x,w⟫_ℝ = ⟪y,w⟫_ℝ :=
    (dense_lift G Δ).induction_on (p := fun w => ⟪x,w⟫_ℝ = ⟪y,w⟫_ℝ)
      w (isClosed_eq (by fun_prop) (by fun_prop)) h
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_left, he, sub_self]

theorem inner_vector_ext {x y : Space G Δ}
    (h : ∀ a : Word, ⟪x, vector G Δ a⟫_ℝ = ⟪y, vector G Δ a⟫_ℝ) : x = y := by
  apply inner_lift_ext
  intro p
  rw [← lin_vector, lin_combine]
  simp only [combine, inner_sum, real_inner_smul_right, h]

def Controlled (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (A : Raw →ₗ[ℝ] Space G Δ) : Prop :=
  ∃ C : ℝ, ∀ p : Raw, ‖A p‖ ≤ C * ‖lift G Δ p‖

theorem controlled_of_inner {A : Raw →ₗ[ℝ] Space G Δ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ p q : Raw, |⟪lift G Δ p, A q⟫_ℝ| ≤ C * ‖lift G Δ p‖ * ‖lift G Δ q‖) :
    Controlled G Δ A := by
  refine ⟨C,fun q => ?_⟩
  have hv : |⟪A q,A q⟫_ℝ| ≤ C * ‖A q‖ * ‖lift G Δ q‖ :=
    (dense_lift G Δ).induction_on (p := fun w => |⟪w,A q⟫_ℝ| ≤ C * ‖w‖ * ‖lift G Δ q‖)
      (A q) (isClosed_le (by fun_prop) (by fun_prop)) (fun p => h p q)
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), sq, mul_comm C,
    mul_assoc] at hv
  rcases (norm_nonneg (A q)).eq_or_lt with he | hp
  · exact he.symm.trans_le (mul_nonneg hC (norm_nonneg _))
  exact le_of_mul_le_mul_left hv hp

def extend (A : Raw →ₗ[ℝ] Space G Δ) : Space G Δ →L[ℝ] Space G Δ :=
  A.extendOfNorm (lift G Δ)

theorem Controlled.eq {A : Raw →ₗ[ℝ] Space G Δ} (h : Controlled G Δ A) (p : Raw) :
    extend A (lift G Δ p) = A p :=
  LinearMap.extendOfNorm_eq (dense_lift G Δ) h p

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end

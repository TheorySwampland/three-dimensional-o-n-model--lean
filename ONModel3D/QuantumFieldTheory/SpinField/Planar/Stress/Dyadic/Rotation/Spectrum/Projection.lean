module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Joint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! # Orthogonal restriction to a closed region of the joint spectrum -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Spectrum

open Critical NonGaussian MeasureTheory Filter
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology InnerProductSpace ComplexConjugate


namespace Region

variable {K H : Type*} [TopologicalSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : C(K, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (s : Set K)

/-- Vectors annihilated by all functions vanishing on `s`. -/
def space : Submodule ℂ H where
  carrier := {v | ∀ f : C(K, ℂ), (∀ z ∈ s, f z = 0) → ρ f v = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun hx hy f hf => by rw [map_add, hx f hf, hy f hf, add_zero]
  smul_mem' := fun c _ hx f hf => by rw [map_smul, hx f hf, smul_zero]

theorem mem_space {v : H} :
    v ∈ space ρ s ↔ ∀ f : C(K, ℂ), (∀ z ∈ s, f z = 0) → ρ f v = 0 := Iff.rfl

theorem closed_space : IsClosed (space ρ s : Set H) := by
  have he : (space ρ s : Set H) =
      ⋂ (f : C(K, ℂ)) (_ : ∀ z ∈ s, f z = 0), {x | ρ f x = 0} := by
    ext x
    simp only [SetLike.mem_coe, mem_space, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [he]
  exact isClosed_iInter fun f => isClosed_iInter fun _ =>
    isClosed_eq (ρ f).continuous continuous_const

instance complete : CompleteSpace (space ρ s) := (closed_space ρ s).completeSpace_coe

def P : H →L[ℂ] H := (space ρ s).starProjection

theorem star_P : star (P ρ s) = P ρ s := isSelfAdjoint_starProjection _

theorem mul_P : P ρ s * P ρ s = P ρ s := (space ρ s).isIdempotentElem_starProjection

theorem complement_norm : ‖1 - P ρ s‖ ≤ 1 := by
  rw [P, ← Submodule.starProjection_orthogonal']
  exact Submodule.starProjection_norm_le _

theorem invariant (f : C(K, ℂ)) {x : H} (hx : x ∈ space ρ s) : ρ f x ∈ space ρ s := by
  intro g hg
  rw [← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp, hx g hg, map_zero]

theorem commute (f : C(K, ℂ)) : P ρ s * ρ f = ρ f * P ρ s := by
  apply ContinuousLinearMap.ext
  intro x
  rw [mul_apply_eq_comp, mul_apply_eq_comp, P]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (invariant ρ s f ((space ρ s).starProjection_apply_mem x))
  intro w hw
  rw [← map_sub, ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint, ← map_star]
  exact Submodule.starProjection_inner_eq_zero x _ (invariant ρ s _ hw)

theorem congr {f g : C(K, ℂ)} (h : ∀ z ∈ s, f z = g z) : ρ f * P ρ s = ρ g * P ρ s := by
  apply ContinuousLinearMap.ext
  intro x
  rw [mul_apply_eq_comp, mul_apply_eq_comp, ← sub_eq_zero, ← sub_apply,
    ← map_sub]
  apply (mem_space ρ s).mp ((space ρ s).starProjection_apply_mem x)
  intro z hz
  rw [ContinuousMap.sub_apply, h z hz, sub_self]

theorem range_restriction {f : C(K, ℂ)} (h : ∀ z ∉ s, f z = 0) :
    P ρ s * ρ f = ρ f := by
  apply ContinuousLinearMap.ext
  intro x
  rw [mul_apply_eq_comp, P, Submodule.starProjection_eq_self_iff]
  intro g hg
  have he : g * f = 0 := by
    apply ContinuousMap.ext
    intro z
    rw [ContinuousMap.mul_apply]
    by_cases hz : z ∈ s
    · rw [hg z hz, zero_mul, ContinuousMap.zero_apply]
    rw [h z hz, mul_zero, ContinuousMap.zero_apply]
  rw [← mul_apply_eq_comp, ← map_mul, he, map_zero, zero_apply]

end Region

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Spectrum
end

module

public import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Tactic.Linarith

/-! Finite norm bounds for a family of orthogonal projections.
The projections need not span the ambient Hilbert space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block

open Filter Function
open scoped InnerProductSpace Topology

variable {Λ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Projections (p : Λ → E →L[ℝ] E) : Prop where
  self : ∀ i x y, ⟪p i x,y⟫_ℝ = ⟪x,p i y⟫_ℝ
  idem : ∀ i x, p i (p i x) = p i x
  other : ∀ i j, i ≠ j → ∀ x, p i (p j x) = 0

namespace Projections

variable {p : Λ → E →L[ℝ] E} (h : Projections p)
include h

theorem pull {I : Type*} {f : I → Λ} (hf : Injective f) : Projections (p ∘ f) :=
  ⟨fun i => h.self (f i),fun i => h.idem (f i),fun i j he => h.other (f i) (f j) (hf.ne he)⟩

theorem orthogonal : OrthogonalFamily ℝ (fun i => (p i).range)
    (fun i => (p i).range.subtypeₗᵢ) := by
  rintro i j hij ⟨_,x,rfl⟩ ⟨_,y,rfl⟩
  change ⟪p i x,p j y⟫_ℝ = 0
  rw [h.self,h.other i j hij,inner_zero_right]

theorem sum_norm (x : Λ → E) (s : Finset Λ) :
    ‖∑ i ∈ s, p i (x i)‖^2 = ∑ i ∈ s, ‖p i (x i)‖^2 :=
  h.orthogonal.norm_sum (fun i => ⟨_,x i,rfl⟩) s

theorem bessel (x : E) (s : Finset Λ) : ∑ i ∈ s, ‖p i x‖^2 ≤ ‖x‖^2 := by
  have hi (i : Λ) : ⟪p i x,x⟫_ℝ = ‖p i x‖^2 := by
    rw [← real_inner_self_eq_norm_sq,h.self,h.self i x (p i x),h.idem]
  have hu := sq_nonneg ‖(∑ i ∈ s, p i x) - x‖
  rw [norm_sub_sq_real,h.sum_norm (fun _ => x),sum_inner] at hu
  simp only [hi] at hu
  linarith only [hu]

theorem contract (i : Λ) (x : E) : ‖p i x‖ ≤ ‖x‖ := by
  classical
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by simpa only [Finset.sum_singleton] using h.bessel x {i})

end Projections
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block
end

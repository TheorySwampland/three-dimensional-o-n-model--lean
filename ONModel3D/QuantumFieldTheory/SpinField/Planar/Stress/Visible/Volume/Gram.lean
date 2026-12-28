module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.Tangent

/-!
# A determinant lower bound from a projected quadratic form

At half the propagation time the matrix in the radial pairing is a
Gram matrix. A lower bound on every linear combination of the columns
then gives the desired determinant comparison.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Volume

open Matrix
open scoped InnerProductSpace

variable {H V W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {t : ℝ} {P : H →L[ℝ] V} {A : H →L[ℝ] W} {k : ℕ}

theorem gram_difference (ht : 0 < t) (h : ∀ x, t * ‖P x‖^2 ≤ ‖A x‖^2)
    (f : Fin k → H) :
    (gram ℝ (A ∘ f) - t • gram ℝ (P ∘ f)).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr
    ⟨(isHermitian_gram _ _).sub ((posSemidef_gram ℝ _).smul ht.le).isHermitian,?_⟩
  intro a
  rw [sub_mulVec,dotProduct_sub,smul_mulVec,dotProduct_smul,
    star_dotProduct_gram_mulVec,star_dotProduct_gram_mulVec,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,smul_eq_mul,sub_nonneg]
  simpa only [map_sum,map_smul,Function.comp_apply] using h (∑ j, a j • f j)

theorem gram_lower (ht : 0 < t) (h : ∀ x, t * ‖P x‖^2 ≤ ‖A x‖^2)
    (f : Fin k → H) (hi : LinearIndependent ℝ (P ∘ f)) :
    t^k * (gram ℝ (P ∘ f)).det ≤ (gram ℝ (A ∘ f)).det := by
  have h₁ := (posDef_gram_of_linearIndependent hi).smul ht
  have h₂ := gram_difference ht h f
  have h₃ := h₁.add_posSemidef h₂
  rw [add_sub_cancel] at h₃
  have hd := StatisticalMechanics.FixedCenter.Five.Linear.det_mono h₁.posSemidef h₃ h₂
  rwa [det_smul,Fintype.card_fin] at hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Volume
end

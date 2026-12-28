module

public import ONModel3D.Definition

/-! # Matrix coefficients for the simultaneous internal rotation of a word -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Spin

open scoped InnerProductSpace

variable {m n : ℕ} (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2)

def coefficient (i j : Fin m → Fin 2) : ℝ :=
  ∏ k, (U (EuclideanSpace.single (i k) 1)) (j k)

theorem entry_symm {N : ℕ+} (V : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (i j : Fin N) :
    (V.symm (EuclideanSpace.single i 1)) j = (V (EuclideanSpace.single j 1)) i := by
  have he := V.inner_map_map (EuclideanSpace.single j 1) (V.symm (EuclideanSpace.single i 1))
  rw [V.apply_symm_apply,real_inner_comm] at he
  simpa [EuclideanSpace.inner_single_left] using he.symm

theorem coefficient_symm (i j : Fin m → Fin 2) :
    coefficient U.symm i j = coefficient U j i :=
  Finset.prod_congr rfl fun k _ => entry_symm U (i k) (j k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Spin
end

module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Dimension bound for a sum of projected lengths
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Volume

open scoped InnerProductSpace

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {e : ι → H}

/-- Each unit basis vector of the subspace pays at most one unit in Bessel's inequality. -/
theorem bessel (V : Submodule ℝ H) [FiniteDimensional ℝ V]
    (he : Orthonormal ℝ e) (s : Finset ι) :
    ∑ i ∈ s, ‖V.starProjection (e i)‖^2 ≤ (Module.finrank ℝ V : ℝ) := by
  let b := stdOrthonormalBasis ℝ V
  have h (x : H) : ‖V.starProjection x‖^2 = ∑ j, ‖⟪x,(b j : H)⟫_ℝ‖^2 := by
    change ‖V.orthogonalProjectionOnto x‖^2 = _
    rw [← b.sum_sq_norm_inner_left]
    simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  simp_rw [h]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun j _ => he.sum_inner_products_le (b j : H)).trans_eq ?_
  have hb (j : Fin (Module.finrank ℝ V)) : ‖(b j : H)‖ = 1 := b.orthonormal.norm_eq_one j
  simp [hb]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Volume
end

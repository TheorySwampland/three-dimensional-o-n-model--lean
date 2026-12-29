module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Triangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.QR

/-! Triangular factors along the eigenflags of a cyclic matrix product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance

open Matrix

variable {I : Type*} [Fintype I] [LinearOrder I]

private theorem unit_pair {U : Matrix I I ℝ} (hu : U * Uᵀ = 1) :
    IsUnit U ∧ IsUnit Uᵀ :=
  ⟨(isUnit_iff_isUnit_det _).mpr (isUnit_det_of_right_inverse hu),
   (isUnit_iff_isUnit_det _).mpr (isUnit_det_of_left_inverse hu)⟩

private theorem undo {U : Matrix I I ℝ} (hu : U * Uᵀ = 1)
    (D : Matrix I I ℝ) : U * (Uᵀ * D) = D := by
  rw [← mul_assoc,hu,one_mul]

/-- Orthogonal coordinates on the three legs in which corresponding
diagonal entries multiply to the prescribed eigenvalues. -/
theorem cycle_diagonal (A B C R : Matrix I I ℝ) (d : I → ℝ)
    (hB : IsUnit B) (hC : IsUnit C) (hR : IsUnit R) (he : A*B*C*R = R * diagonal d) :
    ∃ U V W : Matrix I I ℝ, U * Uᵀ = 1 ∧ V * Vᵀ = 1 ∧ W * Wᵀ = 1 ∧
      ∀ i, (Uᵀ*A*W) i i * (Wᵀ*B*V) i i * (Vᵀ*C*U) i i = d i := by
  obtain ⟨U,_,hu,hr⟩ := qr R
  obtain ⟨V,_,hv,hc⟩ := qr (C*U)
  obtain ⟨W,_,hw,hb⟩ := qr (B*V)
  rw [← mul_assoc] at hb hc
  obtain ⟨hu₁,hu₂⟩ := unit_pair hu
  obtain ⟨hv₁,hv₂⟩ := unit_pair hv
  refine ⟨U,V,W,hu,hv,hw,triangular_cycle hb hc hr
    (((unit_pair hw).2.mul hB).mul hv₁) ((hv₂.mul hC).mul hu₁)
    (hu₂.mul hR) d ?_⟩
  simp only [mul_assoc,undo hu,undo hv,undo hw]
  simpa only [mul_assoc] using congrArg (Uᵀ * ·) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance
end

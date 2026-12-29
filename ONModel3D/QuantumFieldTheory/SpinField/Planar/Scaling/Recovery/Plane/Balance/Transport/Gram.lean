module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Fidelity

/-! Fidelity can be read from any two Gram factors. Polar
contractions compare the two trace norms in both directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem sqrt_symmetric (P : Matrix I I ℝ) : (CFC.sqrt P)ᵀ = CFC.sqrt P := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact (CFC.sqrt_nonneg P).posSemidef.isHermitian.eq

private theorem norm_mul_contractions {U V : Matrix I I ℝ} (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) :
    ‖U * V‖ ≤ 1 :=
  (norm_mul_le U V).trans ((mul_le_of_le_one_left (norm_nonneg V) hU).trans hV)

private theorem nuclear_mul_contractions (A : Matrix I I ℝ) {U V : Matrix I I ℝ}
    (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) : nuclear (U * A * V) ≤ nuclear A := by
  obtain ⟨W,hW,hWA⟩ := trace_attain (U*A*V)
  have ht : ((U*A*V)*W).trace = (A*(V*W*U)).trace := by
    rw [Matrix.mul_assoc U A V,Matrix.mul_assoc U,trace_mul_comm U]
    simp only [Matrix.mul_assoc]
  rw [← hWA,ht]
  exact (le_abs_self _).trans (trace_test A (V*W*U)
    (norm_mul_contractions (norm_mul_contractions hV hW) hU))

theorem fidelity_gram (A B : Matrix I I ℝ) :
    fidelity (Aᵀ*A) (Bᵀ*B) = nuclear (A*Bᵀ) := by
  let S := CFC.sqrt (Aᵀ*A)
  let T := CFC.sqrt (Bᵀ*B)
  obtain ⟨U,hU,hUA,hU'⟩ := polar A
  obtain ⟨V,hV,hVB,hV'⟩ := polar B
  have hVBt : T * Vᵀ = Bᵀ := by
    have h := congrArg Matrix.transpose hVB
    simpa only [transpose_mul,sqrt_symmetric] using h
  have hV't : Bᵀ * V = T := by
    have h := congrArg Matrix.transpose hV'
    simpa only [transpose_mul,transpose_transpose,sqrt_symmetric] using h
  have hUV : U*(S*T)*Vᵀ = A*Bᵀ := calc
    _ = (U*S)*(T*Vᵀ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hUA,hVBt]
  have hUV' : Uᵀ*(A*Bᵀ)*V = S*T := calc
    _ = (Uᵀ*A)*(Bᵀ*V) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU',hV't]
  have hUₜ : ‖Uᵀ‖ ≤ 1 := by
    rwa [← conjTranspose_eq_transpose_of_trivial U,l2_opNorm_conjTranspose]
  have hVₜ : ‖Vᵀ‖ ≤ 1 := by
    rwa [← conjTranspose_eq_transpose_of_trivial V,l2_opNorm_conjTranspose]
  change nuclear (S*T) = nuclear (A*Bᵀ)
  exact le_antisymm (hUV' ▸ nuclear_mul_contractions (A*Bᵀ) hUₜ hV)
    (hUV ▸ nuclear_mul_contractions (S*T) hU hVₜ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance
end

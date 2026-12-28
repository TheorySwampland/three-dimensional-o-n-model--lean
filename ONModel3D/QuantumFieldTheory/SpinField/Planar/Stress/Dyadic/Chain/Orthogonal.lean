module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Definition

/-! # Axial and polar sensor directions under a common orthogonal map -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

variable {Q : Tensor}

theorem det_sq (hQ : Qᵀ * Q = 1) : Q.det * Q.det = 1 := by
  simpa only [det_mul, det_transpose, det_one] using congrArg det hQ

theorem ortho_dot (hQ : Qᵀ * Q = 1) (u v : Point 2) :
    (Q *ᵥ u) ⬝ᵥ (Q *ᵥ v) = u ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hQ, one_mulVec]

theorem triple_transform (Q : Tensor) (u v w : Point 2) :
    (Q *ᵥ u) ⬝ᵥ ((Q *ᵥ v) ⨯₃ (Q *ᵥ w)) = Q.det * (u ⬝ᵥ (v ⨯₃ w)) := by
  have hh : Matrix.of ![Q *ᵥ u, Q *ᵥ v, Q *ᵥ w] = Matrix.of ![u, v, w] * Qᵀ := by
    ext i j
    fin_cases i <;> simp [Matrix.mul_apply, mulVec, dotProduct, mul_comm]
  rw [triple_product_eq_det, triple_product_eq_det]
  change det (Matrix.of ![Q *ᵥ u, Q *ᵥ v, Q *ᵥ w]) = Q.det * det (Matrix.of ![u, v, w])
  rw [hh, det_mul, det_transpose, mul_comm]

theorem ortho_cross (hQ : Qᵀ * Q = 1) (v w : Point 2) :
    (Q *ᵥ v) ⨯₃ (Q *ᵥ w) = Q.det • (Q *ᵥ (v ⨯₃ w)) := by
  have he (u : Point 2) : (Q *ᵥ u) ⬝ᵥ ((Q *ᵥ v) ⨯₃ (Q *ᵥ w)) =
      (Q *ᵥ u) ⬝ᵥ (Q.det • (Q *ᵥ (v ⨯₃ w))) := by
    rw [triple_transform, dotProduct_smul, ortho_dot hQ, smul_eq_mul]
  funext i
  have hr : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  simpa only [mulVec_mulVec, hr, one_mulVec, single_dotProduct, one_mul]
    using he (Qᵀ *ᵥ (Pi.single i 1))

theorem action_mul (hQ : Qᵀ * Q = 1) (A : Tensor) (u : Point 2) :
    (Q * A * Qᵀ) *ᵥ (Q *ᵥ u) = Q *ᵥ (A *ᵥ u) := by
  rw [mulVec_mulVec, Matrix.mul_assoc, hQ, Matrix.mul_one, mulVec_mulVec]

theorem cube_ortho (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    (cubeMatrix π s)ᵀ * cubeMatrix π s = 1 := by
  apply mul_eq_one_comm.mp
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, cubeMatrix, of_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Equiv.apply_eq_iff_eq]
  by_cases h : i = j
  · subst j
    cases s i <;> simp [direction]
  · simp [h, Ne.symm h]

def turn (Q : Tensor) (p : Probe) : Probe :=
  (Q *ᵥ p.1, Q.det • (Q *ᵥ p.2))

def relabel (π : Equiv.Perm (Fin 3)) : Equiv.Perm Label :=
  Equiv.prodCongr (Equiv.refl (Fin 2)) π.symm

def sign (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (b : Label) : ℝ :=
  (direction (s (π.symm b.2)) : ℝ) *
    if b.1 = 0 then 1 else (cubeMatrix π s).det

theorem sign_sq (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (b : Label) :
    sign π s b * sign π s b = 1 := by
  have h (t : Bool) : (direction t : ℝ) * (direction t : ℝ) = 1 := by
    cases t <;> simp [direction]
  unfold sign
  rw [mul_mul_mul_comm, h, one_mul]
  split
  · simp
  · exact det_sq (cube_ortho π s)

theorem turn_probe (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (b : Label) :
    turn (cubeMatrix π s) (probe b) = sign π s b • probe (relabel π b) := by
  have he : cubeMatrix π s *ᵥ Pi.single b.2 1 =
      (direction (s (π.symm b.2)) : ℝ) • (Pi.single (π.symm b.2) 1 : Point 2) := by
    rw [mulVec_single_one]
    funext i
    by_cases hi : i = π.symm b.2
    · subst i
      simp [cubeMatrix]
    · have hh : π i ≠ b.2 := fun h => hi (by rw [← h, π.symm_apply_apply])
      simp [cubeMatrix, hh, hi]
  change turn (cubeMatrix π s) (probe b) = sign π s b • probe (b.1, π.symm b.2)
  by_cases h : b.1 = 0
  · simp [probe, turn, sign, h, he]
  · simp [probe, turn, sign, h, he, smul_smul, mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end

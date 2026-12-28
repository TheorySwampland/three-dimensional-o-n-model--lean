module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius

/-! Six unoriented face diagonals reconstruct the traceless part of any
symmetric polarization. The physical half-width is √2 times the mesh
times the integer offset. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

theorem faceDirection_unit (k : Fin 3) (s : Bool) :
    radius (faceDirection k s) = 1 := by
  rw [faceDirection, Geometry.radius_smul (by positivity)]
  have h : radius (axis (d := 2) (axes k).1 + direction s • axis (axes k).2) = Real.sqrt 2 := by
    simp only [radius, Fin.sum_univ_succ]
    fin_cases k <;> cases s <;>
      norm_num [axis, Pi.single_apply, axes, direction]
  rw [h, inv_mul_cancel₀ (by positivity)]

theorem faceDirection_ne_zero (k : Fin 3) (s : Bool) : faceDirection k s ≠ 0 := by
  intro h
  have hu := faceDirection_unit k s
  simp [h, radius] at hu

theorem faceDirection_two (s : Bool) : faceDirection 2 s = unitDiagonal s := by
  funext i
  fin_cases i <;> cases s <;>
    norm_num [faceDirection, unitDiagonal, axes, axis, Pi.single_apply, direction]

theorem weight_sum (A : Tensor) : (∑ k : Fin 3, ∑ s : Bool, weight A k s) = 0 := by
  simp [weight, Matrix.trace, Fin.sum_univ_three, direction]
  ring

private theorem dyad_entry (k : Fin 3) (s : Bool) (i j : Fin 3) :
    Matrix.vecMulVec (faceDirection k s) (faceDirection k s) i j =
      let b := axis (d := 2) (axes k).1 + direction s • axis (axes k).2
      b i * b j / 2 := by
  have h : (Real.sqrt 2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [faceDirection, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_mul_mul_comm, ← pow_two, h]
  ring

/-- The trace correction in the weights extends the six-direction identity
to symmetric tests with arbitrary trace. -/
theorem face_reconstruction (A : Tensor) (hA : A.IsSymm) :
    (∑ k, ∑ s, weight A k s • Matrix.vecMulVec (faceDirection k s) (faceDirection k s)) =
      A - (A.trace / 3) • (1 : Tensor) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, dyad_entry,
    Matrix.sub_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [weight, Matrix.trace, Fin.sum_univ_three, Fintype.sum_bool, axes, axis, direction,
      Pi.single_apply, hA.apply 0 1, hA.apply 0 2, hA.apply 1 2] <;> ring

theorem face_reconstruction_traceless (A : Tensor) (hA : A.IsSymm) (ht : A.trace = 0) :
    (∑ k, ∑ s, weight A k s • Matrix.vecMulVec (faceDirection k s) (faceDirection k s)) = A := by
  rw [face_reconstruction A hA, ht, zero_div, zero_smul, sub_zero]

/-- The physical offset of a lattice spin is exactly the continuum displacement. -/
theorem position_offset (a : Spacing) (m : ℕ) (k : Fin 3) (s : Bool) :
    position a (offset m k s) = (Real.sqrt 2 * a.val * m) • faceDirection k s := by
  have h : Real.sqrt 2 ≠ 0 := by positivity
  rw [faceDirection, smul_smul, show Real.sqrt 2 * a.val * m * (Real.sqrt 2)⁻¹ =
    a.val * m by field_simp]
  funext i
  simp only [position, offset, axis, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
    smul_eq_mul]
  simp only [zsmul_eq_mul]
  split_ifs <;> push_cast <;> ring

theorem position_add_offset (a : Spacing) (x : Site) (m : ℕ) (k : Fin 3) (s : Bool) :
    position a (x + offset m k s) =
      position a x + (Real.sqrt 2 * a.val * m) • faceDirection k s := by
  rw [← position_offset]
  funext i
  simp [position, mul_add]

theorem position_sub_offset (a : Spacing) (x : Site) (m : ℕ) (k : Fin 3) (s : Bool) :
    position a (x - offset m k s) =
      position a x - (Real.sqrt 2 * a.val * m) • faceDirection k s := by
  rw [← position_offset]
  funext i
  simp [position, mul_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end

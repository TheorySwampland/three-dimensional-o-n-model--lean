module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Affine

/-! A tensor representing the trace-free part of a covariant linear
response. This step concerns arbitrary strains and uses the normalization
of the original two cubic polarizations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology
open Matrix


def Covariant (L : Tensor →ₗ[ℝ] Observable) : Prop :=
  ∀ (A : Tensor) (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (σ : SpinConfiguration 2),
    L A (σ ∘ QFTInfra.Lattice.MaximalCorrelation.signedPermutation π (direction ∘ s)) =
      L (cubeMatrix π s * A * (cubeMatrix π s).transpose) σ

def removeTrace : Tensor →ₗ[ℝ] Tensor where
  toFun A := A - (A.trace / 3) • (1 : Tensor)
  map_add' A B := by rw [trace_add, add_div, add_smul]; abel
  map_smul' d A := by
    simp only [trace_smul, smul_eq_mul, RingHom.id_apply, smul_sub, smul_smul, mul_div_assoc]

private theorem removeTrace_cube (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (A : Tensor) :
    removeTrace (cubeMatrix π s * A * (cubeMatrix π s).transpose) =
      cubeMatrix π s * removeTrace A * (cubeMatrix π s).transpose := by
  have h := Chain.cube_ortho π s
  have h' := mul_eq_one_comm.mp h
  have ht : (cubeMatrix π s * A * (cubeMatrix π s).transpose).trace = A.trace := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul]
  let Q := cubeMatrix π s
  change Q * A * Q.transpose - ((Q * A * Q.transpose).trace / 3) • (1 : Tensor) =
    Q * (A - (A.trace / 3) • (1 : Tensor)) * Q.transpose
  unfold Q
  rw [ht, mul_sub, sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h']

private theorem cube_single (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (i j : Fin 3) :
    cubeMatrix π s * Matrix.single i j 1 * (cubeMatrix π s).transpose =
      ((direction (s (π.symm i)) : ℝ) * (direction (s (π.symm j)) : ℝ)) •
        (Matrix.single (π.symm i) (π.symm j) 1 : Tensor) := by
  ext a b
  obtain ⟨m, rfl⟩ := π.symm.surjective a
  obtain ⟨k, rfl⟩ := π.symm.surjective b
  rw [cubeMatrix_conjugate, Matrix.smul_apply, π.apply_symm_apply, π.apply_symm_apply]
  by_cases h : m = i
  · subst m
    by_cases h' : k = j
    · subst k
      simp
    · simp [Ne.symm h']
  · simp [Ne.symm h]

def represent (L : Tensor →ₗ[ℝ] Observable) (σ : SpinConfiguration 2) : Tensor :=
  Matrix.of fun i j => L (removeTrace (Matrix.single i j 1)) σ

theorem represent_pair (L : Tensor →ₗ[ℝ] Observable) (σ : SpinConfiguration 2) (A : Tensor) :
    contraction A (represent L σ) = L (removeTrace A) σ := by
  have hA : A = ∑ i, ∑ j, A i j • (Matrix.single i j 1 : Tensor) := by
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using Matrix.matrix_eq_sum_single A
  conv_rhs => rw [hA]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

theorem represent_trace (L : Tensor →ₗ[ℝ] Observable) (σ : SpinConfiguration 2) :
    (represent L σ).trace = 0 := by
  have h := represent_pair L σ 1
  have ht : removeTrace 1 = 0 := by
    change (1 : Tensor) - (((1 : Tensor).trace / 3) • (1 : Tensor)) = 0
    norm_num
  rw [ht, map_zero, Pi.zero_apply] at h
  simpa [contraction, Matrix.one_apply, Matrix.trace, ite_mul] using h

variable {L : Tensor →ₗ[ℝ] Observable}

theorem Covariant.cubic (h : Covariant L) : CubicTensor (represent L) := by
  intro σ π s i j
  simp only [represent, Matrix.of_apply]
  rw [h, ← removeTrace_cube, cube_single, map_smul, map_smul, Pi.smul_apply, smul_eq_mul]

theorem represent_of_trace (L : Tensor →ₗ[ℝ] Observable)
    (σ : SpinConfiguration 2) {A : Tensor} (ht : A.trace = 0) :
    contraction A (represent L σ) = L A σ := by
  rw [represent_pair]
  change L (A - (A.trace / 3) • (1 : Tensor)) σ = _
  rw [ht, zero_div, zero_smul, sub_zero]

private theorem paired (T : SpinConfiguration 2 → Tensor) (hT : CubicTensor T)
    (ht : ∀ σ, (T σ).trace = 0) {A : Tensor} (ha : A.IsSymm) (σ : SpinConfiguration 2) :
    contraction A (T σ) =
      orbitSum A .diagonal (fun τ => contraction (polarization .diagonal) (T τ)) σ +
      orbitSum A .shear (fun τ => contraction (polarization .shear) (T τ)) σ := by
  rw [hT.orbitSum ht A ha, hT.orbitSum ht A ha]
  have he : component A .diagonal + component A .shear = A := by
    simp only [component]
    abel
  have hadd (U V : Tensor) :
      contraction (U+V) (T σ) = contraction U (T σ) + contraction V (T σ) := by
    simp only [contraction, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  rw [← hadd, he]

theorem Covariant.reconstruct (h : Covariant L) (Y : Part → Observable)
    (hY : ∀ c, internalAverage (Y c) = L (polarization c)) {A : Tensor}
    (hA : A.IsSymm) (ht : A.trace = 0) (σ : SpinConfiguration 2) :
    contraction A (Grid.tensor Y σ) = L A σ := by
  have he (c : Part) : (fun τ => contraction (polarization c) (Grid.tensor Y τ)) =
      fun τ => contraction (polarization c) (represent L τ) := by
    have hv : L (polarization c) =
        (fun τ => contraction (polarization c) (represent L τ)) :=
      funext (fun τ => (represent_of_trace L τ (polarization_trace c)).symm)
    rw [Grid.tensor_contraction, hY, hv, h.cubic.project]
  rw [← represent_of_trace L σ ht, paired _ (Grid.tensor_cubic Y) (Grid.tensor_trace Y) hA,
    paired _ h.cubic (represent_trace L) hA, he, he]

theorem contraction_affine {P : Grid.Plan} {ν : Grid.Law} {a B D M ℓ K : ℝ} {r : ℕ}
    (hp : P.Valid ν M a B D r) (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hc : Covariant (linear ℓ K hp ha hB hM))
    (hi : ∀ c, internalAverage (P.scalars ν ℓ M K c) = P.scalars ν ℓ M K c)
    {A : Tensor} (hA : A.IsSymm) (ht : A.trace = 0) (σ : SpinConfiguration 2) :
    contraction A (P.value ν ℓ M K σ) = raw ν ℓ M K P.law P.data (weights P A) σ :=
  hc.reconstruct _ (fun c => hi c) hA ht σ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end

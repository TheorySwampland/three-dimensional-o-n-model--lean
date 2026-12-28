module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Cube

/-!
# The cubic average of an arbitrary observable

For a tensor `A` and scalar observable `X`, average the rotated tensors weighted
by the corresponding lattice observations. Reindexing all signed permutations
shows the resulting tensor is covariant. Its polarized scalar projection is fixed
by the matrix-element projector.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)

private abbrev AxisPerm := Equiv.Perm (Fin 3)
private abbrev Signs := Fin 3 → Bool

private def rotateSigns (ρ : AxisPerm) (t : Signs) : Equiv.Perm Signs where
  toFun s i := if t i then s (ρ i) else !(s (ρ i))
  invFun s i := if t (ρ.symm i) then s (ρ.symm i) else !(s (ρ.symm i))
  left_inv s := by
    funext i
    cases h : t (ρ.symm i) <;> simp [h]
  right_inv s := by
    funext i
    cases h : t i <;> simp [h]

private theorem rotateSigns_direction (ρ : AxisPerm) (t s : Signs) (i : Fin 3) :
    direction (rotateSigns ρ t s i) = direction (t i) * direction (s (ρ i)) := by
  cases ht : t i <;> cases hs : s (ρ i) <;> simp [direction, rotateSigns, ht, hs]

private theorem compose_permutation (ρ π : AxisPerm) (t s : Signs) :
    signedPermutation ρ (direction ∘ t) ∘ signedPermutation π (direction ∘ s) =
      signedPermutation (π * ρ) (direction ∘ rotateSigns ρ t s) := by
  funext x i
  simp only [Function.comp_apply, signedPermutation, rotateSigns_direction,
    Equiv.Perm.mul_apply, mul_assoc]

private theorem sum_rotate (ρ : AxisPerm) (t : Signs) (f : AxisPerm → Signs → ℝ) :
    (∑ π, ∑ s, f (π * ρ) (rotateSigns ρ t s)) = ∑ π, ∑ s, f π s := by
  simp_rw [Equiv.sum_comp (rotateSigns ρ t)]
  exact Equiv.sum_comp (Equiv.mulRight ρ) fun π => ∑ s, f π s

/-- Unnormalized tensor-valued cubic average. -/
def cubicAverage (A : Tensor) (X : Observable) (σ : SpinConfiguration 2) : Tensor :=
  ∑ π : Equiv.Perm (Fin 3), ∑ s : Fin 3 → Bool,
    X (σ ∘ signedPermutation π (direction ∘ s)) •
      (cubeMatrix π s * A * (cubeMatrix π s).transpose)

theorem cubicAverage_covariant (A : Tensor) (X : Observable) :
    CubicTensor (cubicAverage A X) := by
  intro σ ρ t i j
  simp only [cubicAverage, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← sum_rotate ρ t (fun π s => X (σ ∘ signedPermutation π (direction ∘ s)) *
    (cubeMatrix π s * A * (cubeMatrix π s).transpose) (ρ.symm i) (ρ.symm j))]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun s _ => ?_
  simp only [Function.comp_assoc, compose_permutation, cubeMatrix_conjugate, rotateSigns_direction,
    Equiv.Perm.mul_apply, Equiv.apply_symm_apply, Int.cast_mul]
  cases t (ρ.symm i) <;> cases t (ρ.symm j) <;>
    simp [show direction true = 1 from rfl, show direction false = -1 from rfl]

private def contractRight (A : Tensor) : Tensor →ₗ[ℝ] ℝ where
  toFun D := contraction A D
  map_add' D E := by simp only [contraction, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' u D := by
    simp only [contraction, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_left_comm _ u, ← Finset.mul_sum]

/-- Any contraction of the cubic average is a scalar matrix-element average. -/
theorem contraction_cubicAverage (B A : Tensor) (X : Observable) (σ : SpinConfiguration 2) :
    contraction B (cubicAverage A X σ) =
      ∑ π : Equiv.Perm (Fin 3), ∑ s : Fin 3 → Bool,
        contraction B (cubeMatrix π s * A * (cubeMatrix π s).transpose) *
        X (σ ∘ signedPermutation π (direction ∘ s)) := by
  change contractRight B (cubicAverage A X σ) = _
  simp only [cubicAverage, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun s _ => ?_
  exact mul_comm _ _

/-- Scalar normalization in the two cubic matrix-element projectors. -/
def projectCoefficient (c : Part) : ℝ :=
  (match c with | .diagonal => 2 | .shear => 3) /
    (48 * contraction (polarization c) (polarization c))

theorem project_eq_cubicAverage (c : Part) (X : Observable) :
    project c X = projectCoefficient c •
      (fun σ => contraction (polarization c) (cubicAverage (polarization c) X σ)) := by
  funext σ
  simp only [Pi.smul_apply, contraction_cubicAverage]
  rfl

/-- Cubic projection fixes its own output for arbitrary input observables. -/
theorem project_idempotent (c : Part) (X : Observable) :
    project c (project c X) = project c X := by
  rw [project_eq_cubicAverage c X, project_smul,
    (cubicAverage_covariant (polarization c) X).project]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Change
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Antipodal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Linear
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Lifting two fixed probes to arbitrary polarizations

Three coordinate permutations suffice for each cubic type. Keeping the
permutations and coefficients independent of the width lets the same
formulas apply to a moving stencil.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped InnerProductSpace

/-- The signed permutation can act either on the configuration or on the
polarization. This identity includes reflections. -/
theorem CubicTensor.contraction_rotate {T : SpinConfiguration 2 → Tensor} (h : CubicTensor T)
    (σ : SpinConfiguration 2) (A : Tensor) (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    contraction A (T (σ ∘ signedPermutation π (direction ∘ s))) =
      contraction (cubeMatrix π s * A * (cubeMatrix π s).transpose) (T σ) := by
  unfold contraction
  refine Fintype.sum_equiv π.symm _ _ fun i => Fintype.sum_equiv π.symm _ _ fun j => ?_
  rw [h, cubeMatrix_conjugate, π.apply_symm_apply, π.apply_symm_apply]
  ring

theorem template_rotate (Δ B : ℝ) (z : Spacing → Spacing) (R : ℕ+) (A : Tensor)
    (hA : A.IsSymm) (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (σ : SpinConfiguration 2) :
    template Δ B z R A (σ ∘ signedPermutation π (direction ∘ s)) =
      template Δ B z R (cubeMatrix π s * A * (cubeMatrix π s).transpose) σ := by
  have hQ : (cubeMatrix π s * A * (cubeMatrix π s).transpose).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    rw [cubeMatrix_conjugate, cubeMatrix_conjugate, hA.apply, mul_comm (direction (s j) : ℝ)]
  rw [template_eq_contraction Δ B z R _ hA, template_eq_contraction Δ B z R _ hQ]
  exact (templateTensor_cubic Δ B z R).contraction_rotate σ A π s

/-- For each omitted axis, put the two retained axes in positions zero and one. -/
def facePermutation : Fin 3 → Equiv.Perm (Fin 3) :=
  ![(Equiv.swap 0 1).trans (Equiv.swap 1 2), Equiv.swap 1 2, Equiv.refl _]

theorem facePermutation_axes (k : Fin 3) :
    (facePermutation k).symm 0 = (axes k).1 ∧ (facePermutation k).symm 1 = (axes k).2 :=
  (show ∀ j : Fin 3, (facePermutation j).symm 0 = (axes j).1 ∧
      (facePermutation j).symm 1 = (axes j).2 by decide) k

/-- The coefficients of the three rotated copies of one polarization. -/
def orbitWeight (A : Tensor) (c : Part) (k : Fin 3) : ℝ :=
  let i := (axes k).1
  let j := (axes k).2
  match c with
  | .diagonal => (A i i - A j j) / 3
  | .shear => 2 * A i j

/-- Extend a reading in the chosen polarization to an arbitrary symmetric test. -/
def orbitSum (A : Tensor) (c : Part) (X : Observable) : Observable :=
  fun σ => ∑ k : Fin 3, orbitWeight A c k * X (σ ∘
    signedPermutation (facePermutation k) (direction ∘ fun _ => true))

theorem orbitSum_smul (A : Tensor) (c : Part) (t : ℝ) (X : Observable) :
    orbitSum A c (t • X) = t • orbitSum A c X := by
  funext σ
  simp only [orbitSum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm _ t]

theorem CubicTensor.orbitSum {T : SpinConfiguration 2 → Tensor} (h : CubicTensor T)
    (ht : ∀ σ, (T σ).trace = 0) (A : Tensor) (hA : A.IsSymm) (c : Part) :
    Fixed.orbitSum A c (fun σ => contraction (polarization c) (T σ)) =
      fun σ => contraction (component A c) (T σ) := by
  funext σ
  have ht' := ht σ
  rw [Matrix.trace_fin_three] at ht'
  cases c
  · simp only [Fixed.orbitSum, contraction_diagonal_polarization, h σ,
      (facePermutation_axes _).1, (facePermutation_axes _).2]
    simp [orbitWeight, axes, direction, contraction, component, Fin.sum_univ_three]
    rw [show T σ 2 2 = -(T σ 0 0 + T σ 1 1) from eq_neg_of_add_eq_zero_right ht']
    ring
  · simp only [Fixed.orbitSum, contraction_shear_polarization, h σ,
      (facePermutation_axes _).1, (facePermutation_axes _).2]
    simp [orbitWeight, axes, direction, contraction, component, Fin.sum_univ_three,
      hA.apply 0 1, hA.apply 0 2, hA.apply 1 2]
    ring

theorem template_component_orbit (Δ B : ℝ) (z : Spacing → Spacing) (R : ℕ+)
    (A : Tensor) (hA : A.IsSymm) (c : Part) :
    template Δ B z R (component A c) =
      orbitSum A c (template Δ B z R (polarization c)) := by
  rw [template_eq_contraction Δ B z R _ (Construction.component_symm hA c),
    template_eq_contraction Δ B z R _ (polarization_symm c)]
  exact ((templateTensor_cubic Δ B z R).orbitSum
    (templateTensor_traceless Δ B z R) A hA c).symm

theorem component_polarization (c : Part) : component (polarization c) c = polarization c := by
  cases c <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [component, polarization]

/-- The physical multiplier and the choice of width commute with the
finite reconstruction of each polarization. -/
theorem readPart_orbit (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration) (a : Spacing)
    (k : ℕ) (A : Tensor) (hA : A.IsSymm) (c : Part) (W : Width) :
    readPart Δ B z D a k A c W =
      orbitSum A c (readPart Δ B z D a k (polarization c) c W) := by
  cases W <;> simp only [readPart, template_component_orbit Δ B z _ A hA c,
    component_polarization, orbitSum_smul]

/-- Before the coordinate rotations, each width prescription still
gives a bounded local observation of the specified cubic type. -/
theorem admissible_readPart_polarization (Δ B : ℝ) (z : Spacing → Spacing)
    (D : Calibration) (a : Spacing) (k : ℕ) (c : Part) (W : Width) :
    Admissible c (readPart Δ B z D a k (polarization c) c W) := by
  cases W with
  | reference =>
    simp only [readPart, component_polarization]
    exact (admissible_template Δ B z (D.base c) c).smul _
  | growing R | calibrated R =>
    simp only [readPart, component_polarization]
    exact ((admissible_template Δ B z (R k) c).smul _).smul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end

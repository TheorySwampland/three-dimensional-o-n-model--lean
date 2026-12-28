module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Variance.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Orbit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Antipodal

/-!
# Six readings with definite stress parities

The polarization attached to each face is independent of the lattice
spacing and both width schedules. The diagonal part removes its trace
when evaluated against the traceless template.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open QFTInfra.LatticeMaximalCorrelation (axisReflection diagonalReflection)

private def turn (π : Equiv.Perm (Fin 3)) :=
  signedPermutation π (direction ∘ fun _ => true)

private theorem turn_axis (π : Equiv.Perm (Fin 3)) (i : Fin 3) :
    axisReflection (π.symm i) 0 ∘ turn π = turn π ∘ axisReflection i 0 := by
  funext x k
  simp [Function.comp_def, turn, signedPermutation, axisReflection, Function.update_apply,
    direction, Equiv.eq_symm_apply]

private theorem turn_diag (π : Equiv.Perm (Fin 3)) (i j : Fin 3) (e : ℤ) :
    diagonalReflection (π.symm i) (π.symm j) e 0 ∘ turn π =
      turn π ∘ diagonalReflection i j e 0 := by
  funext x k
  simp [Function.comp_def, turn, signedPermutation, diagonalReflection, direction,
    Equiv.eq_symm_apply]

theorem StressParity.permute {X : Observable} (h : StressParity X)
    (π : Equiv.Perm (Fin 3)) (t : ℝ) :
    StressParity (fun σ => t * X (σ ∘ signedPermutation π (direction ∘ fun _ => true))) := by
  obtain ⟨i, j, hij, h⟩ := h
  have hr (f g : Site → Site) (he : f ∘ turn π = turn π ∘ g)
      (hg : ∀ σ, X (σ ∘ g) = -X σ) (σ : SpinConfiguration 2) :
      t * X ((σ ∘ f) ∘ turn π) = -(t * X (σ ∘ turn π)) := by
    rw [Function.comp_assoc, he, ← Function.comp_assoc, hg, mul_neg]
  refine ⟨π.symm i, π.symm j, π.symm.injective.ne hij, ?_⟩
  rcases h with h | h
  · exact .inl ⟨hr _ _ (turn_axis π i) h.1, hr _ _ (turn_axis π j) h.2⟩
  · exact .inr ⟨hr _ _ (turn_diag π i j 1) h.1, hr _ _ (turn_diag π i j (-1)) h.2⟩

def orbitPolarization (c : Part) (π : Equiv.Perm (Fin 3)) (t : ℝ) : Tensor :=
  t • (polarization c).submatrix π π

theorem orbitPolarization_symm (c : Part) (π : Equiv.Perm (Fin 3)) (t : ℝ) :
    (orbitPolarization c π t).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [orbitPolarization, Matrix.smul_apply, Matrix.submatrix_apply, (polarization_symm c).apply]

theorem component_orbitPolarization (c : Part) (π : Equiv.Perm (Fin 3)) (t : ℝ) :
    component (orbitPolarization c π t) c = orbitPolarization c π t := by
  have h : component (orbitPolarization c π t) c =
      t • (component (polarization c) c).submatrix π π := by
    cases c <;> ext i j <;> by_cases hi : i = j <;>
      simp [orbitPolarization, component, hi]
  rw [h, component_polarization]
  rfl

theorem template_orbitPolarization (Δ B : ℝ) (z : Spacing → Spacing) (R : ℕ+)
    (c : Part) (π : Equiv.Perm (Fin 3)) (t : ℝ) (σ : SpinConfiguration 2) :
    template Δ B z R (orbitPolarization c π t) σ =
      t * template Δ B z R (polarization c)
        (σ ∘ signedPermutation π (direction ∘ fun _ => true)) := by
  rw [template_eq_contraction _ _ _ _ _ (orbitPolarization_symm c π t),
    template_eq_contraction _ _ _ _ _ (polarization_symm c)]
  dsimp only
  rw [(templateTensor_cubic Δ B z R).contraction_rotate σ (polarization c) π (fun _ => true)]
  simp only [contraction, orbitPolarization, Matrix.smul_apply, Matrix.submatrix_apply,
    cubeMatrix_conjugate, direction, ite_true, Int.cast_one, one_mul, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

theorem readTensor_orbitPolarization (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration) (b : Spacing)
    (k : ℕ) (c : Part) (π : Equiv.Perm (Fin 3)) (t : ℝ) (W : Part → Width) :
    readTensor Δ B z D b k (orbitPolarization c π t) W = fun σ =>
      t * readPart Δ B z D b k (polarization c) c (W c)
        (σ ∘ signedPermutation π (direction ∘ fun _ => true)) := by
  have he := readTensor_component D Δ B z b k (orbitPolarization c π t) W c
  rw [component_orbitPolarization] at he
  rw [he]
  funext σ
  cases W c <;> simp only [readPart, component_orbitPolarization, component_polarization,
    Pi.smul_apply, smul_eq_mul, template_orbitPolarization] <;> ring

theorem stressParity_orbitPolarization (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration) (b : Spacing)
    (k : ℕ) (c : Part) (π : Equiv.Perm (Fin 3)) (t : ℝ) (W : Part → Width) :
    StressParity (readTensor Δ B z D b k (orbitPolarization c π t) W) := by
  rw [readTensor_orbitPolarization]
  exact (StressParity.of_admissible
    (admissible_readPart_polarization Δ B z D b k c (W c))).permute π t

theorem exists_parity_sum {T : Tensor} (hT : T.IsSymm) :
    ∃ (m : ℕ) (S : Fin m → Tensor), (∀ i, (S i).IsSymm) ∧
      ∀ (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration) (b : Spacing)
        (k : ℕ) (W : Part → Width),
        (∀ i, StressParity (readTensor Δ B z D b k (S i) W)) ∧
        readTensor Δ B z D b k T W = ∑ i, readTensor Δ B z D b k (S i) W := by
  let P (c : Part) (i : Fin 3) := orbitPolarization c (facePermutation i) (orbitWeight T c i)
  refine ⟨3+3, Fin.append (P .diagonal) (P .shear), ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact orbitPolarization_symm _ _ _
    · rw [Fin.append_right]
      exact orbitPolarization_symm _ _ _
  intro Δ B z D b k W
  constructor
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact stressParity_orbitPolarization _ _ _ _ _ _ _ _ _ _
    · rw [Fin.append_right]
      exact stressParity_orbitPolarization _ _ _ _ _ _ _ _ _ _
  · rw [Fin.sum_univ_add]
    funext σ
    simp only [Fin.append_left, Fin.append_right, P, readTensor_orbitPolarization]
    rw [readTensor, Pi.add_apply, readPart_orbit Δ B z D b k T hT .diagonal, readPart_orbit Δ B z D b k T hT .shear]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end

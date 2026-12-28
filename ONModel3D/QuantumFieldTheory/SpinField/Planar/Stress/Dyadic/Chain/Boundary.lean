module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Second

/-!
# Boundary of the two rigid-motion chains

The array of coefficients is alternating already. Its bracket
contraction therefore takes one copy of the mixed block and one half
of the angular block. The translation block contributes zero.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

def value (p : Probe) (X : Motion) : ℝ := p.1 ⬝ᵥ X.1 + p.2 ⬝ᵥ X.2

def basis (i : Fin 3) : Point 2 := Pi.single i 1

def axisP (i : Fin 3) : Motion := (basis i, 0)

def axisR (i : Fin 3) : Motion := (0, basis i)

/-- The three components of the antisymmetric part of a table. -/
def skew (f : Fin 3 → Fin 3 → ℝ) : Point 2 :=
  ![f 1 2 - f 2 1, f 2 0 - f 0 2, f 0 1 - f 1 0]

def boundary (C : Probe → Probe → ℝ) : Motion :=
  (skew (fun i j => C (axisR i) (axisP j)),
    (1 / 2 : ℝ) • skew (fun i j => C (axisR i) (axisR j)))

def faceBoundary (C : Probe → Probe → Probe → ℝ) (p q : Probe) : ℝ :=
  value p (boundary (fun a b => C a b q)) - value q (boundary (fun a b => C a b p))

@[simp] theorem arm_zero (p : Probe) : arm 0 p = p.2 := by simp [arm]

@[simp] theorem velocity_zero (X : Motion) : velocity X 0 = X.1 := by simp [velocity]

theorem first_axes (z : Point 2) (X : Motion) (i j : Fin 3) :
    first z X (axisR i) (axisP j) =
      basis j ⬝ᵥ (X.1 ⨯₃ basis i) / 2 + basis i ⬝ᵥ blend z X.2 (basis j) := by
  rw [first_frame]
  simp [first, axisR, axisP]

theorem first_rotations (z : Point 2) (X : Motion) (i j : Fin 3) :
    first z X (axisR i) (axisR j) = X.2 ⬝ᵥ (basis i ⨯₃ basis j) := by
  simp [first, arm, axisR]

theorem blend_symm (z b p q : Point 2) : p ⬝ᵥ blend z b q = q ⬝ᵥ blend z b p := by
  simp only [blend, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm p q, dotProduct_comm z q, dotProduct_comm b q, dotProduct_comm z p,
    dotProduct_comm b p]
  ring

theorem boundary_first (z : Point 2) (X : Motion) : boundary (first z X) = X := by
  have he (i j : Fin 3) :
      first z X (axisR i) (axisP j) - first z X (axisR j) (axisP i) =
        X.1 ⬝ᵥ (basis i ⨯₃ basis j) := by
    rw [first_axes, first_axes, blend_symm z X.2 (basis i) (basis j),
      triple_product_permutation, triple_product_permutation (basis i),
      ← cross_anticomm (basis i) (basis j), dotProduct_neg]
    ring
  apply Prod.ext <;> funext i <;> fin_cases i <;>
    simp [boundary, skew, he, first_rotations, basis, cross_apply, dotProduct, Fin.sum_univ_three] <;>
    ring

theorem second_axes (x y : Point 2) (X : Motion) (p : Probe) (i j : Fin 3) :
    second x y X (axisR i) (axisP j) p =
      (p.2 ⨯₃ basis i) ⬝ᵥ polar (y - x) X.2 (basis j) +
      vertex (basis i) (drift X y - drift X x) (basis j) p.1 / 2 := by
  rw [second_frame]
  simp [angular, axial, triVolume, axisR, axisP, vertex, dotProduct_smul]
  ring

theorem second_rotations (x y : Point 2) (X : Motion) (p : Probe) (i j : Fin 3) :
    second x y X (axisR i) (axisR j) p =
      (basis i ⨯₃ basis j) ⬝ᵥ polar (y - x) X.2 p.1 := by
  rw [second_frame]
  have hp : polar (y - x) X.2 0 = 0 := by simp [polar]
  simp [angular, axial, triVolume, axisR, vertex, hp]

private theorem skew_angular (z : Point 2) :
    (1 / 2 : ℝ) • skew (fun i j => (basis i ⨯₃ basis j) ⬝ᵥ z) = z := by
  funext i
  fin_cases i <;> simp [skew, basis, cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

private theorem skew_mixed (u b v : Point 2) (p : Probe) :
    skew (fun i j => (p.2 ⨯₃ basis i) ⬝ᵥ polar u b (basis j) +
      vertex (basis i) v (basis j) p.1 / 2) =
      (-2 * (u ⬝ᵥ b)) • p.2 - polar u b p.2 + (1 / 2 : ℝ) • (p.1 ⨯₃ v) := by
  funext i
  fin_cases i <;>
    simp [skew, basis, polar, vertex, cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

theorem section_boundary (x y : Point 2) (X : Motion) (p : Probe) :
    boundary (fun a b => second x y X a b p) =
      ((-2 * ((y - x) ⬝ᵥ X.2)) • p.2 - polar (y - x) X.2 p.2 +
       (1 / 2 : ℝ) • (p.1 ⨯₃ (drift X y - drift X x)),
       polar (y - x) X.2 p.1) := by
  simp only [boundary, second_axes, second_rotations, skew_mixed, skew_angular]

private theorem paired_blend (u b p q : Point 2) :
    (p ⬝ᵥ polar u b q) + (q ⬝ᵥ polar u b p) + 2 * (u ⬝ᵥ b) * (p ⬝ᵥ q) =
      p ⬝ᵥ blend u b q := by
  rw [polar_symm u b q p]
  simp only [polar, blend, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm b u]
  ring

theorem boundary_second (x y : Point 2) (X : Motion) :
    faceBoundary (second x y X) = fun p q => first y X p q - first x X p q := by
  funext p q
  let w := drift X y - drift X x
  have he (a b : Point 2) : a ⬝ᵥ (b ⨯₃ w) = w ⬝ᵥ (a ⨯₃ b) :=
    (triple_product_permutation _ _ _).symm
  rw [faceBoundary, section_boundary, section_boundary, first_diff]
  simp only [value, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [he, he, ← cross_anticomm p.1 q.1, dotProduct_neg,
    dotProduct_comm q.1 p.2, dotProduct_comm p.1 q.2]
  linear_combination paired_blend (y - x) X.2 p.2 q.1 - paired_blend (y - x) X.2 q.2 p.1

theorem section_volume (p : Probe) : boundary (fun a b => triVolume a b p) = 0 := by
  apply Prod.ext <;> funext i <;> fin_cases i <;>
    simp [boundary, skew, axisR, triVolume]

theorem boundary_volume : faceBoundary triVolume = 0 := by
  funext p q
  simp [faceBoundary, section_volume, value]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end

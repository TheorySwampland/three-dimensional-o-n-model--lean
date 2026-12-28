module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Definition
public import ONModel3D.QuantumFieldTheory.Infrastructure.Lattice.MaximalCorrelation.Definition
public import Mathlib.Logic.Function.DependsOn

/-!
# A fixed lattice observable of spin two

Each cubic type has its own reference observable and its own positive
normalization. The measurement uses a magnetic pair at opposite sites.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

/-- The two cubic representations in a traceless symmetric tensor. -/
inductive Part
  /-- The two-dimensional diagonal subspace. -/
  | diagonal
  /-- The three-dimensional subspace of off-diagonal entries. -/
  | shear

/-- The fixed polarization for each of the two scalar tests. -/
def polarization : Part → Tensor
  | .diagonal => !![1, 0, 0; 0, -1, 0; 0, 0, 0]
  | .shear => !![0, 1/2, 0; 1/2, 0, 0; 0, 0, 0]

/-- The direction of the antipodal magnetic pair for each test. -/
def ray : Part → Site
  | .diagonal => ![1, 0, 0]
  | .shear => ![1, 1, 0]

/-- Euclidean contraction of two tensor tests. -/
def contraction (A D : Tensor) : ℝ :=
  ∑ i, ∑ j, A i j * D i j

/-- The real matrix of a signed permutation of the lattice. -/
def cubeMatrix (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) : Tensor :=
  Matrix.of fun i j => if π i = j then (direction (s i) : ℝ) else 0

/-- A real spin observable on the original lattice. -/
abbrev Observable : Type := SpinConfiguration 2 → ℝ

/-- The matrix-element projector onto the specified polarization. -/
def project (c : Part) (X : Observable) : Observable :=
  let A := polarization c
  let d : ℝ := match c with
    | .diagonal => 2
    | .shear => 3
  fun σ => d / (48 * contraction A A) *
    ∑ π : Equiv.Perm (Fin 3), ∑ s : Fin 3 → Bool,
      let Q := cubeMatrix π s
      contraction A (Q * A * Q.transpose) *
        X (σ ∘ QFTInfra.Lattice.MaximalCorrelation.signedPermutation π (direction ∘ s))

/-- Bounded Borel observables with fixed finite support, invariant under
the internal orthogonal group and fixed by the cubic projection. -/
def Admissible (c : Part) (X : Observable) : Prop :=
  Measurable X ∧ (∃ C : ℝ, ∀ σ, |X σ| ≤ C) ∧
    (∃ r : ℕ, DependsOn X (box r : Set Site)) ∧
    (∀ O : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2, ∀ σ τ : SpinConfiguration 2,
      (∀ x, (τ x).val = O (σ x).val) → X τ = X σ) ∧ project c X = X

/-- An arbitrary filling outside the free box. It is immaterial once the
observable is supported in the interior of the smaller box. -/
def exterior {N : ℕ+} (i : Fin N) : SpinConfiguration N :=
  fun _ => ⟨EuclideanSpace.single i 1, by simp⟩

/-- Free first absolute moment of the prediction from the outer layer
of the radius-n cube. The inner Gibbs kernel resamples its strict interior. -/
def prediction (X : Observable) (n : ℕ) : ℝ :=
  finiteExpectation (N := 2) betaChi (box (4*n)) 0 fun η =>
    let σ := fillRegion (box (4*n)) (exterior 0) η
    |finiteExpectation betaChi (box (n-1)) (fun x => (σ x).val)
      (fun ξ => X (fillRegion (box (n-1)) σ ξ))|

/-- The three-point calibration using the first real component. -/
def antipodal (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ : ℝ)
    (c : Part) (X : Observable) (n : ℕ) : ℝ :=
  let v : Point 2 := fun i => (ray c i : ℝ)
  let u := (radius v)⁻¹ • v
  let y : Site := n • ray c
  let pair : Observable := fun σ => (σ y).val 0 * (σ (-y)).val 0
  (Real.pi * radius v ^ 3 / (3 * Δ * contraction (polarization c) (Matrix.vecMulVec u u))) *
    (n : ℝ) ^ 3 * (∫ σ, X σ * pair σ ∂ν.toMeasure) / (∫ σ, pair σ ∂ν.toMeasure)

/-- A mesh of inverse integer spacing used to define the local observables. -/
def inverseWidth (R : ℕ+) : Spacing :=
  ⟨(R.val : ℝ)⁻¹, inv_pos.mpr (Nat.cast_pos.mpr R.pos)⟩

/-- The six pairs at width R. The unit is fixed at mesh 1/R and kept
unchanged when the observable is later inserted at another spacing. -/
def template (Δ B : ℝ) (z : Spacing → Spacing) (R : ℕ+) (A : Tensor) : Observable :=
  fun σ => -(R.val : ℝ)⁻¹ ^ 3 * stress Δ B (inverseWidth R) (z (inverseWidth R)) R.val σ 0 A

/-- The two choices of reference width, units and linear coefficients. -/
structure Calibration where
  /-- One fixed width in each cubic type. -/
  base : Part → ℕ+
  /-- The two slow factors, extended positively at small integers. -/
  factor : Part → ℕ → ℝ
  /-- The leading coefficient of a fixed observable in the stated type. -/
  coefficient : Part → Observable → ℝ
  /-- A common threshold for the use of the inverse leading coefficient. -/
  cutoff : ℕ

/-- Uniform slow variation on every compact interval of positive ratios. -/
def Slow (w : ℕ → ℝ) : Prop :=
  ∀ b d : ℝ, 0 < b → b < d → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ k : ℕ, b * n ≤ (k : ℝ) → (k : ℝ) ≤ d * n → |w k / w n - 1| < ε

/-- A single exponent gives a power saving after subtracting precisely
the leading multiple of the reference. Constants can depend on X. -/
def Calibrated (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (D : Calibration) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ c : Part,
    let w := D.factor c
    let L := D.coefficient c
    let U := fun R : ℕ+ => template Δ B z R (polarization c)
    let V := U (D.base c)
    (∀ n, 0 < w n) ∧ (∀ᶠ n in atTop, w n = antipodal ν Δ c V n) ∧ Slow w ∧
    L V = 1 ∧ (∀ R : ℕ+, D.cutoff ≤ R.val → 0 < L (U R)) ∧
    Tendsto (fun R : ℕ+ => L (U R) * w R.val) atTop (𝓝 1) ∧
    (∀ X Y, Admissible c X → Admissible c Y → ∀ a b : ℝ,
      L (a • X + b • Y) = a * L X + b * L Y) ∧
    ∀ X, Admissible c X → ∀ t : ℝ, (t = L X ↔
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        (n : ℝ) ^ 3 * prediction (X - t • V) n +
          |antipodal ν Δ c X n - t * w n| ≤ C * (n : ℝ) ^ (-η))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end

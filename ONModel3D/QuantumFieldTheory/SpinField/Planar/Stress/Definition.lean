module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.Four

/-!
# Six pairs of lattice spins and the single-stress Ward identity

The integer offset is common to all test functions and all separations.
The scalar B in the normalization is measured using just four real spins.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical Critical.Interaction NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open scoped InnerProductSpace Topology ContDiff

/-- A real tensor in the three Euclidean spatial directions. -/
abbrev Tensor : Type := Matrix (Fin 3) (Fin 3) ℝ

/-- The two retained axes, in increasing order, when axis k is omitted. -/
def axes (k : Fin 3) : Fin 3 × Fin 3 :=
  ![(1, 2), (0, 2), (0, 1)] k

/-- The lattice displacement to one of the two ends of an antipodal pair. -/
def offset (m : ℕ) (k : Fin 3) (s : Bool) : Site :=
  Pi.single (axes k).1 (m : ℤ) + Pi.single (axes k).2 (direction s * (m : ℤ))

/-- Face-diagonal weight applied to the traceless part of the symmetric test. -/
def weight (A : Tensor) (k : Fin 3) (s : Bool) : ℝ :=
  A.trace / 3 - A k k + (direction s : ℝ) * A (axes k).1 (axes k).2

/-- Contract a stress observable with A at lattice site x. Each spin has
the magnetic unit z. Here h is a physical length and m counts lattice steps. -/
def stress (Δ B : ℝ) (a z : Spacing) (m : ℕ)
    (σ : SpinConfiguration 2) (x : Site) (A : Tensor) : ℝ :=
  let h := Real.sqrt 2 * a.val * m
  (-(3 * Δ) / (8 * Real.pi * B)) * ((2 * h) ^ (2 * Δ - 3) / 2) * z.val ^ 2 *
    ∑ k : Fin 3, ∑ s : Bool,
      let v := offset m k s
      weight A k s * ⟪(σ (x + v)).val, (σ (x - v)).val⟫_ℝ

/-- Physical position of one lattice site. -/
def position (a : Spacing) (x : Site) : Point 2 :=
  fun i => a.val * (x i : ℝ)

/-- Orthogonal reflection in the plane perpendicular to y. -/
def reflection (y : Point 2) : Tensor :=
  1 - (2 / radius y ^ 2) • Matrix.vecMulVec y y

/-- A contraction with the reflected second tensor. -/
def reflectedPair (y : Point 2) (A D : Tensor) : ℝ :=
  let Q := reflection y
  ∑ i, ∑ j, A i j * (Q * D * Q.transpose) i j

/-- The two-stress coefficient is fixed by the positive four-point reading B. -/
def TwoPoint (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (a : ℕ → Spacing) (z : Spacing → Spacing) (m : ℕ → ℕ) : Prop :=
  ∀ y : Point 2, y ≠ 0 → ∀ A D : Tensor, A.IsSymm → A.trace = 0 →
    D.IsSymm → D.trace = 0 → ∀ p : ℕ → Site,
    Tendsto (fun k => position (a k) (p k)) atTop (𝓝 y) →
    Tendsto (fun k =>
      ∫ σ, stress Δ B (a k) (z (a k)) (m k) σ 0 A *
        stress Δ B (a k) (z (a k)) (m k) σ (p k) D ∂ν.toMeasure) atTop
      (𝓝 (9 * Δ ^ 2 / (64 * Real.pi ^ 2 * B) * reflectedPair y A D / radius y ^ 6))

/-- An arbitrary compactly supported smooth symmetric tensor test. -/
def IsWindow (A : Point 2 → Tensor) : Prop :=
  HasCompactSupport A ∧ (∀ x, (A x).IsSymm) ∧
    ∀ i j, ContDiff ℝ ∞ (fun x => A x i j)

/-- The symmetric derivative of a real vector field. -/
def strain (v : Fin 3 → RealTest) (x : Point 2) : Tensor :=
  Matrix.of fun i j => (fderiv ℝ (v j) x (Pi.single i 1) +
    fderiv ℝ (v i) x (Pi.single j 1)) / 2

/-- One stress test and a finite magnetic word. No separation of supports
is imposed. Each magnetic test is applied to the original lattice spin field. -/
def tested (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (Δ B : ℝ) (a z : Spacing) (m : ℕ) {n : ℕ} (f : Fin n → SpinTest 2)
    (A : Point 2 → Tensor) : ℝ :=
  ∑' x : Site, a.val ^ 3 * ∫ σ,
    stress Δ B a z m σ x (A (position a x)) * (∏ i, z.val * S a σ (f i)) ∂ν.toMeasure

/-- One limit functional for all compact tests at each magnetic order. -/
abbrev Insertion : Type :=
  (n : ℕ) → (Fin n → SpinTest 2) → (Point 2 → Tensor) → ℝ

/-- Unit translation charge and the full divergence term. The vector f i
transforms component by component with scalar dimension Δ. -/
def Ward (μ : FieldLaw 2) (Δ : ℝ) (T : Insertion) : Prop :=
  ∀ (n : ℕ) (f : Fin n → SpinTest 2), (∀ i, HasCompactSupport ⇑(f i)) →
    ∀ v : Fin 3 → RealTest, (∀ i, HasCompactSupport ⇑(v i)) →
      ∃ g : Fin n → SpinTest 2, (∀ i x,
        g i x = ((Δ / 3 - 1) * (strain v x).trace) • f i x -
          fderiv ℝ (f i) x (fun j => v j x)) ∧
        T n f (strain v) = ∑ i, mixedMoment μ (Function.update f i (g i))

/-- One choice of diverging offsets of vanishing physical size realizes
both the two-point coefficient and the Ward identity on the original mesh. -/
def HasStress (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (a : ℕ → Spacing) (z : Spacing → Spacing) (μ : FieldLaw 2) (Δ B : ℝ) : Prop :=
  ∃ (m : ℕ → ℕ) (T : Insertion), (∀ k, 0 < m k) ∧ Tendsto m atTop atTop ∧
    Tendsto (fun k => (a k).val * m k) atTop (𝓝 0) ∧
    TwoPoint ν Δ B a z m ∧ Ward μ Δ T ∧
    ∀ (n : ℕ) (f : Fin n → SpinTest 2), (∀ i, HasCompactSupport ⇑(f i)) →
      ∀ A : Point 2 → Tensor, IsWindow A →
        Tendsto (fun k => tested ν S Δ B (a k) (z (a k)) (m k) f A)
          atTop (𝓝 (T n f A))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end

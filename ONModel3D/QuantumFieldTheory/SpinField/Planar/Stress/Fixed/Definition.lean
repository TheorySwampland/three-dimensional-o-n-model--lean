module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Definition.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Definition.Insertion

/-!
# Common separated correlations and the single-stress identity

The position differences below are taken before evaluation on a compact
set. No collision limit for a pair of stress tensors is imposed.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open scoped Topology ContDiff

/-- One family of mixed correlations at all finite orders. -/
abbrev Correlations : Type := (n : ℕ) → (Fin n → Label) → Config 2 n → ℝ

/-- The spin sector in the same family. -/
def spinSector (K : Correlations) : Kernel 2 :=
  fun n l => K n (Label.spin ∘ l)

/-- The spin sector represents the given field and the shear coefficient
fixes the stress two-point function. -/
def Reads (μ : FieldLaw 2) (Δ B : ℝ) (P : Four) (K : Correlations) : Prop :=
  (∀ n l, ContDiffOn ℝ ∞ (K n l) {x | Function.Injective x}) ∧
  (∃ M, RepresentsMoments μ M ∧ RepresentsSeparated M (spinSector K)) ∧
  (∀ l x, Function.Injective x → spinSector K 4 l x = P l x) ∧
  ∀ y : Point 2, y ≠ 0 → ∀ A D : Tensor, A.IsSymm → A.trace = 0 →
    D.IsSymm → D.trace = 0 →
    K 2 ![.tensor A, .tensor D] ![0, y] =
      9 * Δ ^ 2 / (64 * Real.pi ^ 2 * B) * reflectedPair y A D / radius y ^ 6

/-- Any finite list of forward differences, divided by the physical step
at each application. The empty list reads the original function. -/
def differences {n : ℕ} (a : Spacing) (I : List (Fin n × Fin 3))
    (F : (Fin n → Site) → ℝ) : (Fin n → Site) → ℝ :=
  I.foldr (fun p g x =>
    (g (x + Pi.single p.1 (Pi.single p.2 1)) - g x) / a.val) F

/-- The matching list of partial derivatives in physical coordinates. -/
def derivatives {n : ℕ} (I : List (Fin n × Fin 3)) (F : Config 2 n → ℝ) :
    Config 2 n → ℝ :=
  I.foldr (fun p g x => fderiv ℝ g x (Pi.single p.1 (Pi.single p.2 1))) F

/-- Uniform convergence on compact sets of mutually distinct centers.
Every slot can use its own lattice observable and schedule. -/
def Separated (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (D : Calibration) (K : Correlations)
    (a : ℕ → Spacing) : Prop :=
  ∀ (n : ℕ) (s : Fin n → Slot), (∀ i, Allowed D a (s i)) →
    ∀ (I : List (Fin n × Fin 3)) (L : Set (Config 2 n)), IsCompact L →
    (∀ y ∈ L, Function.Injective y) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ x : Fin n → Site,
      let y := position (a k) ∘ x
      y ∈ L →
        |differences (a k) I (word ν Δ B z D (a k) k s) x -
          (∏ i, coefficient D (s i)) * derivatives I (K n (label ∘ s)) y| < ε

/-- A single insertion against magnetic tests with arbitrarily overlapping
supports, common to both fixed and variable widths. -/
def Contact (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration) (T : Insertion)
    (a : ℕ → Spacing) : Prop :=
  ∀ W : Part → Width, (∀ c, Fits D a (W c)) →
    ∀ (n : ℕ) (f : Fin n → SpinTest 2), (∀ i, HasCompactSupport ⇑(f i)) →
      ∀ A : Point 2 → Tensor, IsWindow A →
        Tendsto (fun k => smeared ν S Δ B z D (a k) k W f A) atTop (𝓝 (T n f A))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end

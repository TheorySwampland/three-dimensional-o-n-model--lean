module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Odd.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Eigen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Weak

/-!
# The low determinant sector

A polar component changes sign in its own coordinate mirror and in no other.
These three signs exclude both kinds of spatial scalars: a true scalar is even
in all mirrors and a pseudoscalar is odd in all of them. Inversion alone does
not separate a pseudoscalar from the current.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Stress Stress.Fixed Stress.Fixed.Gap
open Stress.Insertion
open Stress.Insertion.Radial hiding vector
open PointSplitting (Determinant Multiple)
open scoped Topology InnerProductSpace

/-- The mirror of one coordinate, acting on every point of a word. -/
def mirror {m : ℕ} (k : Fin 3) (y : Config 2 m) : Config 2 m :=
  fun j => Function.update (y j) k (-(y j k))

/-- The mirror signs of a polar component along the axis i. -/
def polarSign (i k : Fin 3) : ℝ := if k = i then -1 else 1

/-- A profile with the mirror signs of the component i of a polar vector. -/
def Axial (i : Fin 3) (H : PointSource.Family) : Prop :=
  ∀ (k : Fin 3) (m : ℕ) (l : Fin m → Fin 2) (y : Config 2 m),
    Function.Injective (withCenter y) →
      H m l (withCenter (mirror k y)) = polarSign i k * H m l (withCenter y)

/-- In the determinant sector every axial limit of degree at most two, up to a
positive gap, is a multiple of the current along the same axis. -/
def AxialClassified (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (G : Mixed) (δ : ℝ) : Prop :=
  ∀ (i : Fin 3) (n : ℕ → ℕ), Tendsto n atTop atTop → ∀ V : PointSource n, V.Degree (2 + δ) →
    (∀ j, Determinant (V.X j)) → ∀ H : PointSource.Family, V.Profile ν z H → Axial i H →
      ∃ c : ℝ, Multiple G H (Pi.single i c)

/-- Both components occur an odd number of times. -/
def Charged {n : ℕ} (l : Fin n → Fin 2) : Prop :=
  ∀ j : Fin 2, (∏ k, if l k = j then (-1 : ℝ) else 1) = -1

/-- The determinant character of a radial vector under the two internal
mirrors and the exchange of the components. -/
structure Odd {E : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} (x : Space E Δ) : Prop where
  charged : ∀ a : Word, ¬Charged a.label → ⟪x, Radial.vector E Δ a⟫_ℝ = 0
  exchange : ∀ (n : ℕ) (l : Fin n → Fin 2) (y : Config 2 n), Good y →
    ⟪x, state E Δ (fun k => 1 - l k) y⟫_ℝ = -⟪x, state E Δ l y⟫_ℝ

/-- Multiplicity one at energy two: a primary polar vector of the determinant
sector is proportional to the given current on all magnetic words. -/
def CurrentSimple (K : Kernel 2) (Δ : ℝ) (G : Mixed) : Prop :=
  ∀ v : Fin 3 → Space (magneticExtension K) Δ, WardFlux.WeakVector (magneticExtension K) Δ 2 v →
    (∀ i, Odd (v i)) → ∃ c : ℝ, ∀ (i : Fin 3) (a : Word),
      ⟪v i, Radial.vector (magneticExtension K) Δ a⟫_ℝ = c * ((a.scale Δ)⁻¹ *
        G (a.length + 1) (Fin.cons (vector i) (Current.spin ∘ a.label)) (Fin.cons 0 a.outer))

/-- Absence of a determinant pseudoscalar up to energy p. A primary vector with
all three mirrors odd is a candidate that inversion does not exclude. -/
def NoPseudoscalar (K : Kernel 2) (Δ p : ℝ) : Prop :=
  ∀ d : ℝ, d ≤ p → ∀ x ∈ Primary (magneticExtension K) Δ d, Odd x →
    (∀ (k : Fin 3) (n : ℕ) (l : Fin n → Fin 2) (y : Config 2 n), Good y →
      ⟪x, state (magneticExtension K) Δ l (mirror k y)⟫_ℝ =
        -⟪x, state (magneticExtension K) Δ l y⟫_ℝ) → x = 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end

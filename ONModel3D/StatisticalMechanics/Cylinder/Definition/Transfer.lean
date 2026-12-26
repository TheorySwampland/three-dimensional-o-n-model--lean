module

public import ONModel3D.StatisticalMechanics.Cylinder.Definition.Mode
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# The periodic square layer and the vacuum transfer

The symmetric kernel splits the layer interactions in half. Positive
eigenvalues are read on continuous wave functions. The energy is the
negative logarithm of the ratio to the largest eigenvalue.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder

open MeasureTheory
open scoped InnerProductSpace

/-- The periodic square of width L. -/
abbrev Square (L : ℕ+) : Type := Fin 2 → ZMod L.val

/-- A complete spin layer of the cylinder. -/
abbrev Layer (N L : ℕ+) : Type := Square L → Spin N

/-- The layer wave functions used for the nonzero transfer eigenvalues. -/
abbrev Wave (N L : ℕ+) : Type := C(Layer N L, ℂ)

variable {N d L : ℕ+}

/-- Sum of the spin products on all positive horizontal bonds. -/
def horizontal (s : Layer N L) : ℝ :=
  ∑ x, ∑ i : Fin 2, ⟪(s x).val, (s (x + Pi.single i 1)).val⟫_ℝ

/-- Zero-field symmetric transfer kernel before vacuum normalization. -/
def kernel (β : ℝ) (s t : Layer N L) : ℝ :=
  Real.exp (β * ((horizontal s + horizontal t) / 2 +
    ∑ x, ⟪(s x).val, (t x).val⟫_ℝ))

/-- The unnormalized transfer eigenvalue equation. -/
def IsEigenfunction (β value : ℝ) (f : Wave N L) : Prop :=
  ∀ s : Layer N L, (∫ t, (kernel β s t : ℂ) * f t
    ∂(Measure.pi fun _ : Square L => sphereLaw N)) = (value : ℂ) * f s

/-- The positive leading eigenvalue fixes the infinite-cylinder vacuum. -/
def IsVacuumValue (N L : ℕ+) (β lead : ℝ) : Prop :=
  0 < lead ∧ IsGreatest {r : ℝ | ∃ f : Wave N L, f ≠ 0 ∧ IsEigenfunction β r f} lead

/-- Integer momenta use the half-open fundamental square. The value
`none` means that all momenta are counted together. -/
def Admissible (L : ℕ+) (p : Option Momentum) : Prop :=
  ∀ k, p = some k → ∀ i, -(L.val : ℤ) ≤ 2 * k i ∧ 2 * k i < L.val

/-- Eigenvalue equations for the two generators of transverse translation. -/
def HasMomentum (p : Option Momentum) (f : Wave N L) : Prop :=
  ∀ k, p = some k → ∀ (i : Fin 2) (s : Layer N L),
    f (fun x => s (x + Pi.single i 1)) =
      Complex.exp (Complex.I * (2 * Real.pi * (k i : ℝ) / L.val : ℝ)) * f s

/-- The two layers differ by a single global spin rotation or reflection. -/
def Rotates (g : GroupO N) (s t : Layer N L) : Prop :=
  ∀ x, (fun i => (t x).val i) = g.val.mulVec (fun i => (s x).val i)

/-- The linear map F intertwines the representation R and the layer
action. Its entire image has the same energy E and transverse momentum. -/
def IsCopy (β lead : ℝ) (R : Action N d) (p : Option Momentum) (E : ℝ)
    (F : Carrier d →ₗ[ℂ] Wave N L) : Prop :=
  (∀ (g : GroupO N) (s t : Layer N L), Rotates g s t →
    ∀ x, F (R g x) t = F x s) ∧
  ∀ x, IsEigenfunction β (lead * Real.exp (-E)) (F x) ∧ HasMomentum p (F x)

/-- The multiplicity space for a set of energies, counted before tensoring
with the carrier of R. -/
def copies (β lead : ℝ) (L : ℕ+) (R : Action N d) (p : Option Momentum) (I : Set ℝ) :
    Submodule ℂ (Carrier d →ₗ[ℂ] Wave N L) :=
  Submodule.span ℂ {F | ∃ E ∈ I, IsCopy β lead R p E F}

/-- Internal singlets with energies in I. -/
def singlets (β lead : ℝ) (N L : ℕ+) (p : Option Momentum) (I : Set ℝ) :
    Submodule ℂ (Wave N L) :=
  Submodule.span ℂ {f | (∀ (g : GroupO N) (s t : Layer N L), Rotates g s t → f t = f s) ∧
    HasMomentum p f ∧ ∃ E ∈ I, IsEigenfunction β (lead * Real.exp (-E)) f}

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder
end

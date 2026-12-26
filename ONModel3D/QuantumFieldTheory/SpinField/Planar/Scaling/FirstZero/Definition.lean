module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Definition.Classification
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Definition.Complex
public import ONModel3D.QuantumFieldTheory.SpinField.Definition.Conformal
public import Mathlib.Analysis.Analytic.Basic

/-!
# The first negative zero of the two-source generating function

The lattice statistic always uses the same Gaussian probe. In the comparison
with an inverted source, the two spacings tend to zero independently.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero

open Critical Critical.Interaction NonGaussian Filter MeasureTheory
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped Topology

/-- Positive and negative charge windows, in that order. -/
abbrev Source : Type := Fin 2 → RealTest

/-- The fixed real test used to choose the variance unit. -/
def GaussianProbe (p : RealTest) : Prop :=
  ∀ x, p x = (2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(radius x ^ 2) / 2)

/-- Both source windows are nonnegative and compactly supported in the open set. -/
def SupportedIn (D : Set (Point 2)) (A : Source) : Prop :=
  ∀ i, (∀ x, 0 ≤ A i x) ∧ HasCompactSupport ⇑(A i) ∧ tsupport ⇑(A i) ⊆ D

/-- Sum of the L¹ and supremum norms of both source windows. -/
def size (A : Source) : ℝ :=
  ∑ i, ((∫ x, |A i x|) + sSup (Set.range fun x => |A i x|))

/-- The generating function at w = -1/u, evaluated with t = i/√u and w = t². -/
def sourceValue (μ : FieldLaw 2) (A : Source) (u : ℝ) : ℂ :=
  ∫ ω, Complex.exp ((Complex.I / Real.sqrt u) *
    (magnetic ω (A 0) + starRingEnd ℂ (magnetic ω (A 1)))) ∂μ.toMeasure

/-- Negative reciprocal of the negative real zero closest to zero.
The value is zero when there is no negative real zero. -/
def first (μ : FieldLaw 2) (A : Source) : ℝ :=
  sSup (insert 0 {u : ℝ | 0 < u ∧ sourceValue μ A u = 0})

/-- Euclidean ball with center h times the first basis vector. -/
def axialBall (h r : ℝ) : Set (Point 2) :=
  {x | radius (x - Pi.single 0 h) < r}

/-- The source transforms with the Jacobian of inversion and weight δ
at each insertion. Sources here vanish near the pole. -/
def Inverted (δ : ℝ) (A B : Source) : Prop :=
  ∀ i x, B i x = if x = 0 then 0 else
    radius x ^ (2 * δ - 6) * A i ((radius x ^ 2)⁻¹ • x)

variable (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)

/-- First parameter in the probe unit at the specified lattice spacing. -/
def parameter (p : RealTest) (A : Source) (a : Spacing) : ℝ :=
  first (law ν S (probeUnit ν S p) a) A

/-- The size bound is chosen once for all increments. The limits can
depend on the increment. -/
def LocalConvergence (p : RealTest) (D : Set (Point 2)) (A : Source) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ B : Source, SupportedIn D B → size B < ε →
    ∃ t : ℝ, Tendsto (parameter ν S p (A + B)) atBot (𝓝 t)

/-- The order on the pair of spacings is the product order. Only the
positive part of the difference has to vanish. -/
def InversionTest (p : RealTest) (D : Set (Point 2)) (A : Source) (δ : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ B : Source, SupportedIn D B → size B < ε →
    ∃ C : Source, Inverted δ (A + B) C ∧
      Tendsto (fun a : Spacing × Spacing =>
        max (parameter ν S p (A + B) a.1 - parameter ν S p C a.2) 0) atBot (𝓝 0)

/-- A single full-mesh limit in the unit two-point convention. Every
positive change of field unit with a nonzero weak limit has the same
dimension and rescales every reconstruction by the same field factor. -/
def HasConformalLimit (δ : ℝ) : Prop :=
  1 / 2 < δ ∧ δ ≤ 3 / 4 ∧
  ∃ (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
    (W : JointDistribution 2 (Fin 2)) (K : Kernel 2),
    HasFieldLimit atBot (law ν S z) μ ∧ IsNondegenerate μ ∧
    HasNonGaussianMarginal μ ∧ HasNonzeroTwoPoint (N := 2) W ∧
    HasNonzeroTruncatedFourPoint W ∧ Reconstructs μ M W ∧
    (∀ e : SpinSpace 2, ‖e‖ = 1 → ∀ f : Fin 4 → RealTest, IsQuartet f →
      fourthCumulant μ e f < 0) ∧
    Scales μ δ ∧ OrthogonalLaw μ ∧ RepresentsSeparated M K ∧
    (∀ n l x, Function.Injective x → AnalyticAt ℝ (K n l) x) ∧
    Conformal K δ ∧ UnitTwoPoint K δ ∧
    ClassifiesNonzeroLimits ν z (fun a σ => (z a).val • S a σ) μ W ∧
    ∀ η, IsCompetingLimit ν S η → ∀ d : ℝ, Scales η d ↔ d = δ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero
end

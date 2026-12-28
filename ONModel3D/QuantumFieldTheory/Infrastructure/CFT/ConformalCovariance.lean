module

public import ONModel3D.QuantumFieldTheory.Infrastructure.CFT.Primary
public import ONModel3D.QuantumFieldTheory.Infrastructure.Theory.Symmetry.WardIdentity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Finite and infinitesimal conformal motions

The finite changes of chart are similarities and inversion–translation–inversion.
The two frame reflections in a special conformal transformation compose to
a proper rotation. This formulation does not impose a parity symmetry.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.CFT

open QFTInfra.Foundation QFTInfra.Field.CorrelationFunction Matrix

/-- A conformal Killing field in translation, rotation, dilation and
special conformal coordinates. -/
structure Generator (d : ℕ) where
  /-- Translation vector. -/
  b : Point d
  /-- Infinitesimal rotation in the coordinate basis. -/
  R : Frame d
  /-- Dilation rate at the origin. -/
  rate : ℝ
  /-- Special conformal parameter. -/
  c : Point d
  /-- The rotation preserves the Euclidean metric to first order. -/
  hR : R.transpose = -R

variable {d : ℕ}

/-- The geometric velocity of an insertion. -/
def Generator.velocity (g : Generator d) (u : Point d) : Point d :=
  g.b + g.R.mulVec u + g.rate • u + (2 * (g.c ⬝ᵥ u)) • u - (radius u ^ 2) • g.c

/-- Divergence of the velocity divided by spacetime dimension. -/
def Generator.dilation (g : Generator d) (u : Point d) : ℝ :=
  g.rate + 2 * (g.c ⬝ᵥ u)

/-- The antisymmetric part of the Jacobian, with the component index first. -/
def Generator.rotation (g : Generator d) (u : Point d) : Frame d :=
  g.R + (2 : ℝ) • (vecMulVec u g.c - vecMulVec g.c u)

/-- The axis as a point. -/
def axis (i : Axis d) : Point d := Pi.single i 1

/-- The generator Kᵢ with velocity 2xᵢx − |x|²eᵢ. Its variation at the
origin is Kᵢ on field labels and includes position transport elsewhere. -/
def Generator.specialConformal (i : Axis d) : Generator d where
  b := 0
  R := 0
  rate := 0
  c := axis i
  hR := Matrix.transpose_zero.trans neg_zero.symm

/-- Unit-sphere inversion, used away from its pole. -/
def inversion (x : Point d) : Point d := (radius x ^ 2)⁻¹ • x

/-- Orthogonal factor of the derivative of inversion. -/
def reflection (x : Point d) : Frame d :=
  1 - (2 / radius x ^ 2) • vecMulVec x x

/-- Plane rotation with generator Eᵢⱼ − Eⱼᵢ for distinct i and j. -/
def planeRotation (i j : Axis d) (t : ℝ) : Frame d :=
  1 + (Real.cos t - 1) • (vecMulVec (axis i) (axis i) + vecMulVec (axis j) (axis j)) +
    Real.sin t • (vecMulVec (axis i) (axis j) - vecMulVec (axis j) (axis i))

/-- Reciprocal conformal factor of a finite special conformal transformation. -/
def denominator (b x : Point d) : ℝ :=
  1 - 2 * (b ⬝ᵥ x) + radius b ^ 2 * radius x ^ 2

/-- A special conformal transformation in the finite chart. -/
def special (b x : Point d) : Point d :=
  (denominator b x)⁻¹ • (x - (radius x ^ 2) • b)

/-- Proper rotation of the local frame under this transformation. -/
def specialRotation (b x : Point d) : Frame d :=
  if radius x = 0 then 1 else reflection (inversion x - b) * reflection x

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Infinitesimal action on every local field, including descendants. -/
def Generator.variation (g : Generator d) (A : ConformalAction d V) :
    Theory.Symmetry.Variation d V where
  velocity := g.velocity
  act x v :=
    (∑ i, (g.velocity x i : ℂ) • A.P i v) + (g.dilation x : ℂ) • A.D v +
    (∑ i, ∑ j, ((g.rotation x i j : ℂ) / 2) • A.M i j v) +
    ∑ i, (g.c i : ℂ) • A.K i v

/-- Primary tensor covariance under finite special conformal transformations.
Derivatives in the local labels supply the law on descendants. -/
def SpecialCovariant (A : ConformalAction d V) (G : SeparatedKernel d V ℂ) : Prop :=
  ∀ (n : ℕ) (a : Fin n → V) (Δ : Fin n → ℝ), (∀ i, IsPrimary A (Δ i) (a i)) →
    ∀ x : Config d n, Function.Injective x → ∀ b : Point d,
      (∀ i, 0 < denominator b (x i)) →
        G n a x = ((∏ i, denominator b (x i) ^ (-Δ i) : ℝ) : ℂ) *
          G n (fun i => A.rotate (specialRotation b (x i)) (a i)) (special b ∘ x)

end QFTInfra.CFT
end

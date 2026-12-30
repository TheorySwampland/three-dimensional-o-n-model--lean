module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Count.Corrected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Flat.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Field

/-! A common lattice for the round sources and their variations.
Both holes use one absolute magnetic unit, one smoothed spin field
and one scalar primitive. Variations act on the logarithmic length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion

open Critical MeasureTheory Real Stress.Fixed
open QFTInfra.Foundation (Point radius)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Selection.Speed (spacing)

structure Frame where
  ν : ProbabilityMeasure (SpinConfiguration 2)
  t : ℝ
  ρ : ℝ
  A : Observable
  V : Fin 3 → Observable

def cut (r : ℝ) (x : Point 2) := smoothTransition (2-radius x^2/(4*r^2))

def kernel (ρ : ℝ) (x : Point 2) :=
  (ρ^3 * Sphere.flatMass 0)⁻¹ * Sphere.flatWeight 0 0 (ρ⁻¹ • x)

namespace Frame

variable (F : Frame)

def position (z : Site) : Point 2 := fun j => Count.dilation (exp F.t) j z

def point (x : Point 2) : Observable := fun σ =>
  ∫ y, kernel F.ρ y * ((σ (Collision.cell (spacing F.t) (x-y))).val 0 / amp F.ν F.t)

def field (f : Point 2 → ℝ) : Observable :=
  fun σ => ∫ x, f x * F.point x σ

def weight (f : Point 2 → ℝ) : Observable := fun σ => exp (F.field f σ)

def mean (f : Point 2 → ℝ) (X : Observable) := Gap.Pressure.tilted F.ν (F.weight f) X

def extent (u : ℝ) := ⌈8*(u*exp F.t)⌉₊

def clip (u : ℝ) (z : Site) := cut u (F.position z) * ((exp F.t)^3)⁻¹

def defect := Primitive.defect (exp F.t) F.V F.A

def flux (u : ℝ) :=
  Count.flux (F.extent u) (F.clip u) (Count.dilation (exp F.t)) F.defect F.A

def count (u : ℝ) := Count.beta F.ν (F.flux u)

def correction (u : ℝ) (z : Site) (ω : Point 2 → ℝ) :=
  F.count u - (3 - codim F.ν (F.t + ω (F.position z)))

def removed (u : ℝ) (z : Site) (f : Point 2 → ℝ) (x : Point 2) :=
  f x * cut u (x - F.position z)

/-- The undifferentiated scalar is only observed through a hole. -/
def insert (u : ℝ) (z : Site) (f ω : Point 2 → ℝ) : Observable :=
  (shift z F.A * fun σ => exp (-F.field (F.removed u z f) σ)) -
    (F.correction u z ω * f (F.position z)) • F.point (F.position z)

def one (u : ℝ) (z : Site) (f ω : Point 2 → ℝ) :=
  F.mean f (F.insert u z f ω)

/-- Connected insertion at the origin and the site z. -/
def pair (u v : ℝ) (z : Site) (f ω : Point 2 → ℝ) :=
  F.mean f (F.insert u 0 f ω * F.insert v z f ω) - F.one u 0 f ω * F.one v z f ω

def source (W ω : Point 2 → ℝ) (x : Point 2) :=
  W x * gain F.ν F.t (exp (ω x))

def response (u v : ℝ) (z : Site) (W ω b : Point 2 → ℝ) :=
  deriv (fun r : ℝ => F.pair u v z (F.source W (ω + r • b)) (ω + r • b)) 0

/-- First spatial moment with fixed inner and outer cutoffs. -/
def moment (u v a L : ℝ) (f ω : Point 2 → ℝ) (i : Fin 3) :=
  ∑ z ∈ box (F.extent L), ((exp F.t)^3)⁻¹ * cut L (F.position z) *
    (1-cut a (F.position z)) * F.position z i * F.pair u v z f ω

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion
end

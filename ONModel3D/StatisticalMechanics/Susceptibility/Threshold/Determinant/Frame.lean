module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous.Quadratic
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Interface

/-! Normalized magnetic dipoles and the two readings of one lattice insertion.
The remote response uses the same denominator for all tests at a given mesh.
The sample weights have unit mass before the change of magnetic units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant

open PhaseDiagram Synchronous Direction

structure Frame where
  a : ℝ
  H : ℝ
  X : Point → Reading
  Y : Reading
  site : Point → Site

/-- Finite probability weights on pairs of positions. The index type, points
and weights may all vary with the mesh. -/
structure Sample where
  J : Type
  [finite : Fintype J]
  p : J → Point × Point
  w : J → ℝ
  nonneg : ∀ j, 0 ≤ w j
  mass : ∑ j, w j = 1

attribute [instance] Sample.finite

namespace Frame

variable (F : Frame)

def charge (x z : Point) : XY.Charge Site :=
  XY.evaluation (F.site x) / XY.evaluation (F.site z)

def W (x z : Point) : Reading := (F.a ^ 2)⁻¹ • dipole (F.site x, F.site z)

def ell (β : ℝ) (V : Reading) : ℝ := cov (XY.freeState β) V F.Y / F.H

def m (β : ℝ) : Pair := fun x z => E (XY.freeState β) (F.W x z)

def l (β : ℝ) : Pair := fun x z => F.ell β (F.W x z)

def f (β : ℝ) : Triple := fun y x z => E (XY.freeState β) (F.X y * F.W x z)

def h (β : ℝ) : Triple := fun y x z => F.ell β (F.X y * F.W x z)

def cross (β : ℝ) (y : Point) (p : Point × Point) : ℝ :=
  F.m β p.1 p.2 * F.h β y p.1 p.2 - F.l β p.1 p.2 * F.f β y p.1 p.2

def average (β : ℝ) (y : Point) (S : Sample) : ℝ :=
  ∑ j, S.w j * F.cross β y (S.p j)

/-- The second coefficient of the *whole* synchronous square.
Both copies of a dipole use the same magnetic normalization. -/
def quadratic (β : ℝ) (y : Point) (S : Sample) : ℝ :=
  second (XY.freeState β) (F.X y) F.Y
    (fun j => F.charge (S.p j).1 (S.p j).2) (fun j => S.w j / F.a ^ 4) / F.H

end Frame

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant
end

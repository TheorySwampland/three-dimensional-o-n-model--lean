module

public import ONModel3D.StatisticalMechanics.Cylinder.Spectral.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Energy.Definition
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! Shape pressure and vacuum-normalized heat trace at fixed integer aspect ratio on the even widths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Filter Real
open scoped Topology

def widths : Filter ℕ+ := atTop ⊓ 𝓟 {L : ℕ+ | Even L.val}

def d (N : ℕ+) := ((N.val : ℝ) - 1) / 2

def cN (N : ℕ+) := (2 : ℝ) ^ (((N.val : ℝ) - 3) / 2) *
  Real.Gamma ((N.val : ℝ) / 2) / Real.sqrt Real.pi

def omega (k : Mode) := 2 * Real.pi * Energy.length k

def B (r : ℕ) := -2 * ∑' k : Mode, Real.log (1 - Real.exp (-(r : ℝ) * omega k))

def Z (N L : ℕ+) (β : ℝ) (r : ℕ) := Spectral.partition N L β (r * L.val)

def theta (N L : ℕ+) (β : ℝ) (r : ℕ) :=
  Spectral.theta N L β (Vacuum.lead N L β) (r * L.val)

def H (N L : ℕ+) (β : ℝ) (r : ℕ) := Real.log (theta N L β r)

def D (N L : ℕ+) (β p : ℝ) (r : ℕ) :=
  Real.log (Z N L β r) - (r : ℝ) * (L.val : ℝ) ^ 3 * p

def C (N L : ℕ+) (β p : ℝ) :=
  (L.val : ℝ) * Real.log (Vacuum.lead N L β) - (L.val : ℝ) ^ 3 * p

def main (N L : ℕ+) (ρ : ℝ) (r : ℕ) :=
  d N * (Real.log (ρ * L.val / r) + B r) - Real.log (cN N)

def scale (N L : ℕ+) (ρ : ℝ) (r : ℕ) :=
  1 / cN N * (ρ * L.val / r) ^ d N * Real.exp (d N * B r)

def Pressure (N : ℕ+) (β ρ p c : ℝ) : Prop :=
  ∀ r : ℕ, 0 < r → Tendsto (fun L => D N L β p r -
    (d N * (Real.log (ρ * L.val / r) + r * c + B r) - Real.log (cN N))) widths (𝓝 0)

def Lower (N : ℕ+) (β : ℝ) : Prop :=
  ∃ A : ℝ, ∀ r : ℕ, 0 < r →
    ∀ᶠ L in widths, d N * Real.log ((L.val : ℝ) / r) - A ≤ H N L β r

def Asymptotic (N : ℕ+) (β ρ : ℝ) : Prop :=
  ∀ r : ℕ, 0 < r →
    Tendsto (fun L => theta N L β r / scale N L ρ r) widths (𝓝 1)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end

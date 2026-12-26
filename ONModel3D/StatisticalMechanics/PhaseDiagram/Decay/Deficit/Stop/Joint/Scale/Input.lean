module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Four.Better
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Slice.Stable

/-! The constants, exponents and costs of a single observation scale. See positive/single.md (1)–(6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance

open MeasureTheory Finset Ladder Endpoint
open Ladder.Insert (Scale)
open Report (Record)
open Joint (Mark Layout)

variable {A C p δ : ℝ} {L : ℕ}

/-- Constants independent of the scale and the protocol. -/
structure Factor (A C p : ℝ) where
  principal : ℝ
  residual : ℝ
  strength : ℝ
  moment : ℝ
  response : ℝ
  stable : ℝ
  drift : One.Principal A C principal
  shift : One.Residual A C residual
  peak : Four.Moment p strength moment
  column : One.Bound response stable

theorem factor (hA : 1 ≤ A) (hC : 1 ≤ C) (hp : 2 ≤ p) : Nonempty (Factor A C p) := by
  obtain ⟨D,hD⟩ := One.principal hA hC
  obtain ⟨E,hE⟩ := One.residual hA hC
  obtain ⟨ε,M,hM⟩ := Four.moment hp
  obtain ⟨ε',Q,hQ⟩ := One.bound
  exact ⟨D,E,ε,M,ε',Q,hD,hE,hM,hQ⟩

/-- The prices used at the common stop. -/
structure Rate where
  y : ℝ
  a : ℝ
  t : ℝ
  u : ℝ
  k : ℝ
  ω : ℝ
  x : ℝ
  ε : ℝ
  E : ℝ

/-- The insertion price at one of the two radii. -/
def price (L : ℕ) (y : ℝ) : ℝ := (y^6)⁻¹ * (((16*L : ℕ) : ℝ))^3

/-- A constant enough to pay for the rising part of the scalar noise. -/
def strength : ℝ := 1 + 9/2 * (16 * Real.exp 1 * 4)

namespace Rate

variable (r : Rate)

def moving (τ : ℝ) := r.a * (√τ + r.ω)
def low (τ : ℝ) := 40 * r.moving τ
def cubic (τ : ℝ) := r.k * (√τ + r.ω)
def third (τ : ℝ) := r.t * √τ + r.x
def heat (τ : ℝ) := 20 * √τ * r.y^4 * r.u
def sheet (C τ : ℝ) := r.heat τ + 3 * r.E * C
def plain (τ : ℝ) := r.y / 100 * (√τ + r.ω)
def error (τ : ℝ) := strength * r.y^2 * (τ + r.ω)

end Rate

/-- The room needed by the scalar estimates. Only `L` appears in the insertion prices. -/
structure Fits (F : Factor A C p) (r : Rate) (L : ℕ) : Prop where
  coefficient : 1 ≤ C
  positive : 0 < r.y
  small : r.y ≤ 1
  base : 0 < r.u
  lower : r.u ≤ r.a
  bound : r.a ≤ 1
  cap : 80 * r.u ≤ r.t
  moderate : r.t ≤ r.a/2
  margin : 0 < r.k
  room : 6*r.k ≤ r.u
  slack : 1000*r.k ≤ r.y
  tiny : 0 < r.ω
  tiny_le : r.ω ≤ 1
  extra : 0 < r.x
  fit : r.x ≤ r.k*r.ω
  residual : r.x ≤ 1/10000
  energy : 0 ≤ r.E
  shift : 12 * r.E * C ≤ r.x
  paid : F.residual * price L r.y * r.E ≤ r.x
  principal : 10000 * F.principal * price L r.y * r.a^2 ≤ r.k
  plain : 10^6 * F.principal * price L r.y * r.a ≤ r.y
  cubic : 320*C*r.y*r.u ≤ r.k
  negligible : 48*C^2*r.E ≤ r.y^3*r.k*r.ω
  peak : 10*F.moment*r.k ≤ r.ε*r.u
  strength : Balance.strength * r.y^2 ≤ F.strength
  stable : 2 * Balance.strength * r.y^2 ≤ F.response
  final : F.stable * Balance.strength * r.y^2 ≤ 1

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance
end

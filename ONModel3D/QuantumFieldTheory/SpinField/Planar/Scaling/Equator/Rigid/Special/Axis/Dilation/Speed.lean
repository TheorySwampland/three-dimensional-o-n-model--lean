module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Regular
public import UniqueCFT.Conformal.Domain.HeatTail

/-! The local speed of the two light cones of a physical vacuum. On smooth
local vectors both cone generators are differences of two generators of
double cones which are only slightly larger than the localization region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation

open UniqueCFT.Diamond.Domain UniqueCFT.Geometry.Wedge UniqueCFT.Modular
open UniqueCFT.Geometry.Pulse (time position)
open UniqueCFT.Modular.Inclusion (Ground StandardAt)
open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The open future cone. -/
def forward : Set Point := {p | ‖position p‖ < time p}

/-- The open past cone. -/
def backward : Set Point := {p | ‖position p‖ < -time p}

/-- The double cone of radius r with center at time s. -/
def ball (s r : ℝ) : Set Point := (fun p => p + s • unit) '' core r

/-- A closed graph pair of the double cone of radius ρ, smooth in time in both slots. -/
structure Local (G : Ground E) (T : Translation E) (ρ : ℝ) (x y : E) : Prop where
  graph : (x,y) ∈ closure (vacuumPairs (G.net.alg (core ρ)) G.vacuum)
  left : SmoothVector (along T unit) x
  right : SmoothVector (along T unit) y

/-- The modular group of an algebra with standard vacuum, with the sign of U(t) = exp(itK). -/
abbrev flow {G : Ground E} {O : Set Point} (h : StandardAt (G.net.alg O) G.vacuum) :
    OneParameterUnitaryGroup E := group (standard h.1 h.2)

/-- Both cones are standard, and their generators have finite speed on local vectors. -/
structure Speed (G : Ground E) (T : Translation E) : Prop where
  future : StandardAt (G.net.alg forward) G.vacuum
  past : StandardAt (G.net.alg backward) G.vacuum
  ball : ∀ s r : ℝ, 0 < r → StandardAt (G.net.alg (ball s r)) G.vacuum
  bound : ∀ ρ s r : ℝ, 0 < ρ → ρ + |s| < r → ∀ h : StandardAt (G.net.alg (Dilation.ball s r)) G.vacuum,
    ∃ C : ℝ, ∀ x y, Local G T ρ x y → x ∈ (flow h).generatorDomain ∧
      ‖energy (flow h) x‖ ≤ C * (‖x‖ + ‖y‖ + ‖(velocity (along T unit))^[5] x‖)
  forward : ∀ ρ s r : ℝ, 0 < ρ → 0 < s → ρ + s < r → ∀ x y, Local G T ρ x y →
    ∀ (h : StandardAt (G.net.alg (Dilation.ball s r)) G.vacuum)
      (k : StandardAt (G.net.alg (Dilation.ball (-s) r)) G.vacuum),
      x ∈ (flow future).generatorDomain ∧ energy (flow future) x =
        (r/(2*s)) • (energy (flow h) x - energy (flow k) x)
  backward : ∀ ρ s r : ℝ, 0 < ρ → 0 < s → ρ + s < r → ∀ x y, Local G T ρ x y →
    ∀ (h : StandardAt (G.net.alg (Dilation.ball s r)) G.vacuum)
      (k : StandardAt (G.net.alg (Dilation.ball (-s) r)) G.vacuum),
      x ∈ (flow past).generatorDomain ∧ energy (flow past) x =
        -((r/(2*s)) • (energy (flow h) x - energy (flow k) x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Path.Network
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-! The two real coordinates of the XY spin give independent edge
multiplicities before angular integration. Both colors use the same
squared radius at a site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Colour

open NonGaussian.Bridge (Graph)
open Stress.Fixed.Gap.Arm.Band.Path (Network)
open scoped ENNReal

abbrev Config (E : Type) := Fin 2 → E → ℕ

variable {I E : Type} (g : Graph I E)

/-- The undirected degree in one color. A loop contributes two ends. -/
def d [Fintype E] [DecidableEq I] (n : E → ℕ) (x : I) : ℕ :=
  ∑ e, ((if g.left e = x then n e else 0) + (if g.right e = x then n e else 0))

/-- Mixed moment of the two real spin coordinates at squared radius q. -/
def M (q : ℝ) (a b : ℕ) : ℝ :=
  if Even a ∧ Even b then
    (Nat.doubleFactorial (a-1) : ℝ) * Nat.doubleFactorial (b-1) * q^((a+b)/2) /
      (2^((a+b)/2) * (Nat.factorial ((a+b)/2) : ℝ))
  else 0

def weight [Fintype I] [Fintype E] [DecidableEq I] (q : I → ℝ) (n : Config E) : ℝ≥0∞ :=
  ENNReal.ofReal ((∏ c, ∏ e, (g.coupling e)^(n c e) / (Nat.factorial (n c e) : ℝ)) *
    ∏ x, M (q x) (d g (n 0) x) (d g (n 1) x))

def Across (B S : I → Prop) (b : E → Bool) : Prop :=
  ∃ x y, B x ∧ S y ∧ (Network.mk g.left g.right).Linked b x y

def Safe (B S : I → Prop) (n : Config E) : Prop :=
  ∀ c, ¬ Across g B S (fun e => decide (0 < n c e))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Colour
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Pairing

/-! The signed quadratic test and two types of four-point contractions from xy-cft/kelvin/bond.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Bond

open MeasureTheory Finset
open QuantumFieldTheory.SpinField.NonGaussian.Bridge
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain (variance spread)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
  {g : Graph I E} {f q : I → ℝ}

def four (g : Graph I E) (q : I → ℝ) (a b x y : I) : ℝ :=
  Sector.residual g q (Pi.single a 1 + Pi.single b 1) (Pi.single x 1 + Pi.single y 1)

def same (g : Graph I E) (q f : I → ℝ) (a b : I) : ℝ :=
  ∑ x, ∑ y, f x * f y * four g q a b x y

def change (g : Graph I E) (q f : I → ℝ) (a b : I) : ℝ :=
  (∑ x, ∑ y, f x * f y * four g q a x b y) - response g q a b * variance g f q

def Minimal (g : Graph I E) (q f : I → ℝ) : Prop :=
  ∀ r, 0 ≤ r → r ≤ q → r ≠ q → variance g f r < variance g f q

def single (D : Finset I) : I → ℝ := fun x => if x ∈ D then 1 else 0

def Subgraph (g₀ g : Graph I E) : Prop :=
  g.left = g₀.left ∧ g.right = g₀.right ∧ g.coupling ≤ g₀.coupling

structure Best (g₀ g : Graph I E) (q f : I → ℝ) : Prop where
  sub : Subgraph g₀ g
  nonneg : 0 ≤ q
  le : q ≤ 1
  max : ∀ g', Subgraph g₀ g' → ∀ r, 0 ≤ r → r ≤ 1 → variance g' f r ≤ variance g f q
  min : Minimal g q f

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Bond
end

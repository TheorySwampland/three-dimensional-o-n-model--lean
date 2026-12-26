module

public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Definition
import Mathlib.Tactic

/-! Visible gradients and their conditional weighted divergence for the homogeneous positive field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ghost

open MeasureTheory MvPolynomial FixedCenter
open FixedCenter.Large.Projection (Poly ev visible outside)
open QuantumFieldTheory.SpinField.Critical

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {β h K : ℝ} {p : Site →+ T}

def w (ψ : Poly T N) (k : Fin N) (σ : T → Spin N) (i : T) : ℝ :=
  ev (pderiv (i,k) ψ) σ

def potential (N : ℕ+) (β : ℝ) (p : Site →+ T) : Poly T N :=
  ∑ k ∈ outside (0:Fin N) 0, Large.Sign.hiddenPoly k (Sign.interaction β p)

def flux (β : ℝ) (p : Site →+ T) (h : ℝ) (ψ : Poly T N) (σ : T → Spin N) : ℝ :=
  ev (Large.Sign.height 0 (fun _ => h) (Large.Sign.grad ψ)) σ -
    ∑ i, Sign.field β p h σ i *
      ev (Large.Sign.gain 0 (Sign.interaction β p) (potential N β p) (Large.Sign.grad ψ) i) σ

abbrev law (N : ℕ+) (β : ℝ) (p : Site →+ T) (h : ℝ) := (Activation.fieldLaw β p (0 : Fin N) h).toMeasure

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ghost
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Step.Expansion

/-! Read the open lines in the difference angle by Cartesian
differentiation. The observable of the unexposed coordinate may also
depend on the common angle. The vertical action is dealt with separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response

open MeasureTheory NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Endpoint.Fold (law first second)
open Endpoint.Fold.Step (insert terms)

abbrev Test (I : Type) := (I → Circle) → (I → ℝ) → ℝ

variable {I E : Type}

def Smooth (P : Test I) : Prop :=
  Continuous (Function.uncurry P) ∧ ∀ [DecidableEq I] (a : I), ∃ D : Test I,
    Continuous (Function.uncurry D) ∧
      ∀ u y (β : ℝ → ℝ) (w : ℝ), β 0 = 0 → HasDerivAt β w 0 →
        HasDerivAt (fun t => P u (y + β t • Pi.single a 1)) (w * D u y) 0

variable [Fintype I] [Fintype E] (g : Graph I E)

def scan (P : Test I) (r : I → ℝ) (p : XY.Charge I) (l : List I) : ℝ :=
  ∫ z, insert g 1 0 p l z.1 (first r z) (second r z) * P z.1 (second r z) ∂law I

abbrev Flow (I : Type) := (I → ℝ) → XY.Charge I → List I → ℝ

/-- The differential inequality only requires a lower bound on the
stopping terms. Extra admissible pairings give nonnegative terms. -/
structure Propagates [DecidableEq I] (R : Flow I) : Prop where
  bounded : ∀ l : List I, ∃ C : ℝ, 0 ≤ C ∧ ∀ r, 0 ≤ r → r ≤ 1 → ∀ p, -C ≤ R r p l
  zero : ∀ (r : I → ℝ) (p : XY.Charge I) (a : I) (l : List I),
    R (Function.update r a 0) p (a::l) = 0
  growth : ∀ (r : I → ℝ) (p : XY.Charge I) (a : I) (l : List I) (t : ℝ),
    ∃ d : ℝ, HasDerivAt (fun s => R (Function.update r a s) p (a::l)) d t ∧
      (0 ≤ Function.update r a t → Function.update r a t ≤ 1 →
        t * terms g p l a (R (Function.update r a t)) ≤ d)

variable (w : I → ℝ)

def loss (r : I → ℝ) : ℝ := ∑ i, w i * (1 - r i ^ 2)

def probe : Test I := fun _ y => ∑ i, w i * (1 - 2 * y i ^ 2)

def reward (K ε : ℝ) (L : List I) : Test I :=
  fun u y => Endpoint.Fold.word y L * (K - ε * probe w u y)

/-- The positive table pays any excess over K at the residual radii. -/
def Pays (P : Test I) (K : ℝ) : Prop :=
  ∀ r : I → ℝ, 0 ≤ r → r ≤ 1 → ∀ p : XY.Charge I,
    max 0 (loss w r - K) * scan g 1 r p [] ≤ scan g P r p []

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response
end

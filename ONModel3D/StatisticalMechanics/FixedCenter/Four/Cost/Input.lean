module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Price.Definition

/-! The two kinds of one-pair inputs and the variance of a sum
restricted to a fixed sampled set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost

open Finset MeasureTheory LeeYang PhaseDiagram Moderate
open Chance (selected both force vacant)
open scoped Classical

variable {T : Type} [Fintype T] [DecidableEq T]
  {N : ℕ+} {a b : Fin N}

variable (hab : a ≠ b) (H : Space N T → ℝ) (c d : Fin N) (h t : ℝ)

def payment (ω : T → Bool) (i j : T) : ℝ :=
  if i = j then
    Price.price (Record.law H) (signal c) h t (harmonic hab H univ i) (diagTest b i) ω i i
  else
    Price.price (Record.law H) (signal c) h t (plane hab H univ i j) (pairTest b d i j) ω i j

def squareSum (c : Fin N) (S : Finset T) (σ : Space N T) := ∑ i ∈ S, (σ (.inr i)).val c ^ 2

structure Input (C : ℝ) : Prop where
  diag : ∀ i, Price.Input (Record.law H) (signal c) h (harmonic hab H univ i)
    (mag hab H univ i) (fun _ => 1) (diagTest b i)
  pair : ∀ i j, i ≠ j → Price.Input (Record.law H) (signal c) h (plane hab H univ i j)
    (triple hab H univ i j) (kernel hab H univ i j) (pairTest b d i j)
  variance : ∀ ω : T → Bool,
    (∫ σ, (squareSum c (selected ω) σ - ∫ τ, squareSum c (selected ω) τ ∂Record.law H)^2
      ∂Record.law H) ≤
    C * ∑ i ∈ selected ω, ∑ j ∈ selected ω, payment hab H c d h t ω i j

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost
end

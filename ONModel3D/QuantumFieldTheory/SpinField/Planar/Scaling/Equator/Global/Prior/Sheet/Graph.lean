module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Definition
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases

/-! Sets of lattice sites near finitely many Lipschitz graphs. Each
graph has its own orthonormal frame. The first coordinate of the frame
is the height over the other two, and distances to the graph are
measured along the height. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Sheet

open Finset
open scoped Matrix

/-- A function of two real coordinates in an orthonormal frame of
three-dimensional space, Lipschitz with constant b. -/
structure Graph (b : ℝ) where
  frame : Matrix (Fin 3) (Fin 3) ℝ
  orthogonal : frame * frameᵀ = 1
  height : ℝ → ℝ → ℝ
  lipschitz : ∀ u v u' v', |height u v - height u' v'| ≤ b * (|u - u'| + |v - v'|)

namespace Graph

variable {b : ℝ}

def coordinate (g : Graph b) (x : Site) (i : Fin 3) : ℝ := ∑ j, g.frame i j * (x j : ℝ)

/-- The site x lies within a of the graph along the height. -/
def Near (g : Graph b) (a : ℝ) (x : Site) : Prop :=
  |g.coordinate x 0 - g.height (g.coordinate x 1) (g.coordinate x 2)| ≤ a

/-- A graph over the zero-time plane, in the lattice coordinates. -/
def upright (f : ℝ → ℝ → ℝ)
    (hf : ∀ u v u' v', |f u v - f u' v'| ≤ b * (|u - u'| + |v - v'|)) : Graph b where
  frame := 1
  orthogonal := by simp
  height := f
  lipschitz := hf

theorem near_upright {f : ℝ → ℝ → ℝ}
    {hf : ∀ u v u' v', |f u v - f u' v'| ≤ b * (|u - u'| + |v - v'|)} {a : ℝ} {x : Site} :
    (upright f hf).Near a x ↔ |(x 0 : ℝ) - f (x 1) (x 2)| ≤ a := by
  simp [Near, coordinate, upright, Matrix.one_apply]

end Graph

/-- An arbitrary subset of the b-neighbourhood of k graphs with
Lipschitz constant b. -/
def Covered (k : ℕ) (b : ℝ) (J : Finset Site) : Prop :=
  ∃ g : Fin k → Graph b, ∀ x ∈ J, ∃ i, (g i).Near b x

theorem Covered.mono {k : ℕ} {b : ℝ} {J K : Finset Site} (h : Covered k b K) (hj : J ⊆ K) :
    Covered k b J := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g, fun x hx => hg x (hj hx)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Sheet
end

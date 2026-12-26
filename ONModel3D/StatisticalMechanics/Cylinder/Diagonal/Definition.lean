module

public import ONModel3D.StatisticalMechanics.Cylinder.Periodic.Definition
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-! A finite atomic spin grid, with square roots of the atomic weights attached to the two ends of each step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Diagonal

open MeasureTheory PhaseDiagram
open scoped Matrix InnerProductSpace

variable {N L : ℕ+} {P : Type}

abbrev Site (L : ℕ+) := Periodic.T L.val L
abbrev Row (P : Type) (L : ℕ+) := Square L → P
abbrev Mat (P : Type) (L : ℕ+) := Matrix (Row P L) (Row P L) ℝ

def total [Fintype P] (β : ℝ) (x : P → Spin N) (w : P → ℝ)
    (F : (Site L → Spin N) → ℝ) : ℝ :=
  ∑ σ : Site L → P, (∏ u, (w (σ u))^2) *
    torusWeight β (FixedCenter.Large.prismMap L.val L.val) (x ∘ σ) * F (x ∘ σ)

def level (rev : Bool) (s : Site L) : ZMod L.val := s.1 + if rev then -s.2.1 else s.2.1

def offset (s : Site L) (p : ℕ) : Square L := ![s.1 - p, s.2.2]

def hop (rev : Bool) (s : Site L) (j : ℕ) : Site L :=
  (s.1 + j, s.2.1 + (if rev then -(j : ZMod L.val) else j), s.2.2)

def span (p k q : ℕ) : ℕ := 2 * (2*p+k) + q

def delta (L : ℕ+) (d : ZMod L.val) : Square L := Pi.single 0 d

def slide (d : ZMod L.val) (s : Row P L) : Row P L := fun z => s (z - delta L d)

def shift (P : Type) [DecidableEq P] {L : ℕ+} (d : ZMod L.val) : Mat P L :=
  Matrix.of fun s t => if slide d s = t then 1 else 0

def insert [DecidableEq P] (x : P → Spin N) (f : Spin N → ℝ) (u : Square L) : Mat P L :=
  Matrix.diagonal fun σ : Row P L => f (x (σ u))

def weight (w : P → ℝ) (s : Row P L) : ℝ := ∏ z, w (s z)

def rung (x : P → Spin N) (s : Row P L) : ℝ :=
  ∑ z, ⟪(x (s z)).val, (x (s (z + Pi.single 1 1))).val⟫_ℝ

def bridge (x : P → Spin N) (s t : Row P L) : ℝ :=
  ∑ z, (⟪(x (s z)).val, (x (t (z + delta L 1))).val⟫_ℝ +
    ⟪(x (s z)).val, (x (t z)).val⟫_ℝ)

def Q (L : ℕ+) (β : ℝ) (x : P → Spin N) (w : P → ℝ) : Mat P L :=
  Matrix.of fun s t => (weight w s * weight w t) *
    Real.exp (β * ((rung x s + rung x t) / 2 + bridge x s t))

def D [Fintype P] (L : ℕ+) (β : ℝ) (x : P → Spin N) (w : P → ℝ) : Mat P L :=
  Q L β x w * (Q L β x w)ᵀ

def T (L : ℕ+) (β : ℝ) (x : P → Spin N) (w : P → ℝ) : Mat P L :=
  Matrix.of fun s t => (weight w s * weight w t) * kernel β (x ∘ s) (x ∘ t)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Diagonal
end

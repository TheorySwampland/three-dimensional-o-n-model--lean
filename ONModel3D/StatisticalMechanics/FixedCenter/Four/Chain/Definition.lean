module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf.Graph
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Doubling

/-! Finite angular observations of a subdivided edge. The coordinates
are the vertex angles, the central angle and the successive angle
increments along each branch. Only the terminal bond is shifted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain

open Finset MeasureTheory PhaseDiagram
open Leaf (Side corner)
open Five.Angular (Flow)
open Large.Plane (tablePartition)
open scoped Classical

variable {V E : Type} {m : ℕ}

abbrev Vertex (V E : Type) (m : ℕ) := (V ⊕ E) ⊕ (Side E × Fin m)
abbrev Bond (E : Type) (m : ℕ) := Side E ⊕ (Side E × Fin m)

def src (u v : E → V) (i : Side E) : V ⊕ E := .inl (corner u v i)
def dst (V : Type) (i : Side E) : V ⊕ E := .inr i.1
def shift (t : E → ℝ) (i : Side E) := if i.2 then t i.1 else 0

def χ (u v : E → V) : Bond E m → XY.Charge (Vertex V E m)
  | .inl i => XY.evaluation (.inl (src u v i)) / XY.evaluation (.inl (dst V i)) /
      ∏ j : Fin m, XY.evaluation (.inr (i,j))
  | .inr a => XY.evaluation (.inr a)

def strength (k : Side E → ℝ) (c : Side E × Fin m → ℝ) := Sum.elim k c
def bias (t : E → ℝ) : Bond E m → ℝ := Sum.elim (shift t) 0

variable [Fintype V] [Fintype E] (u v : E → V)
  (k : Side E → ℝ) (c : Side E × Fin m → ℝ) (t : E → ℝ)

def Z := (tablePartition (χ u v) (strength k c) (bias t)).re
def ratio := Z u v k c t / Z u v k c 0
def gain := Real.log (ratio u v k c t)

def base (n : Flow (Side E)) := Five.Angular.atom (src u v) (dst V) k (shift t) n

def weight (n : Flow (Side E)) := base u v k t n *
  ∏ a : Side E × Fin m, Bessel.I (c a) (Arrow.net n a.1).natAbs

def divisor := ∏ a : Side E × Fin m, Bessel.I (c a) 0

def normal (n : Flow (Side E)) := base u v k t n *
  ∏ a : Side E × Fin m, (Bessel.I (c a) (Arrow.net n a.1).natAbs / Bessel.I (c a) 0)

def partition := Z u v k c t / divisor c
def law (n : Flow (Side E)) := normal u v k c t n / partition u v k c t

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain
end

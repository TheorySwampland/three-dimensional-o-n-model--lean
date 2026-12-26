module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood.Normal
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood.Mass
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Window.Continuity

/-! Exponential moments of the count on a specified terminal bond.
Multiplying that strength by exp(1) marks each of its arrows once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Terminal

open Finset MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Classical

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ B : ℝ}

variable [Fintype V] [Fintype E] (G : Graph N V E) (t : E → ℝ) (i : Side E)

def scale (o : Bool) := Window.scale (o,true) (Real.exp 1)

def moment (Δ : ℝ) (ω : World N V E m) :=
  ∑' n, Likelihood.mass G Δ t n ω * Real.exp (Arrow.total n i : ℝ)

def ratio (Δ : ℝ) (z : Path N V E m) :=
  Chain.Z G.u G.v (Likelihood.bump (G.k z true) i 1) (innerRate Δ z true) t /
    Chain.Z G.u G.v (G.k z true) (innerRate Δ z true) 0

theorem scale_range (o : Bool) (j : Window.Arm) : scale o j ∈ Set.Icc 1 (Real.exp 1) := by
  unfold scale Window.scale
  split <;> simp [Real.one_le_exp zero_le_one]

variable [DecidableEq V] [DecidableEq E]

def count (s : ℝ) (x : Snapshot N V E) :=
  Leaf.K G.u G.v (G.amp x.1 true) t s (G.T x.1 s x.2 true) i

def innerCount (s : ℝ) (x : Snapshot N V E) :=
  Leaf.C G.u G.v (G.amp x.1 true) t s (G.T x.1 s x.2 true) i

def charge (s : ℝ) (x : Snapshot N V E) :=
  Real.exp (G.gain t s x) * Real.exp (count G t i s x)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Terminal
end

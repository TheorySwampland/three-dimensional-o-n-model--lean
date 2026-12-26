module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rotation.Law
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow.Definition

/-! The two terms of the negative angular derivative in centerstep/move.md (3), using the local unit direction of each leaf. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rotation

open Finset MeasureTheory Real
open Four.Stream (Graph Base World Snapshot Center Index now)
open LeeYang (prior)
open Leaf (Side corner)
open scoped ENNReal ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} (G : Graph N V E)

def cross (z w : ℂ) := (w * conj z).re / ‖z‖ ^ 2

def spinRate (q : Base N V E) (i : Side E) :=
  let v := corner G.u G.v i
  cross (G.A q.1 v true) (G.A q.1 v false) + cross (q.2 (i.1,true)) (q.2 (i.1,false))

def mixed (q : Base N V E) (i : Side E) :=
  let v := corner G.u G.v i
  G.A q.1 v false * conj (q.2 (i.1,true)) + G.A q.1 v true * conj (q.2 (i.1,false))

def leafRate (s : ℝ) (x : Snapshot N V E) (i : Side E) :=
  (conj (Flow.unit G x.1 s x.2 i) * mixed G x.1 i).re

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def U (t : E → ℝ) (s : ℝ) (x : Snapshot N V E) :=
  Leaf.terminal G.u G.v (G.amp x.1 true) t s (G.T x.1 s x.2 true)

def W (t : E → ℝ) (s : ℝ) (x : Snapshot N V E) :=
  Leaf.central G.u G.v (G.amp x.1 true) t s (G.T x.1 s x.2 true)

def rate (t : E → ℝ) (s : ℝ) (x : Snapshot N V E) (i : Side E) :=
  U G t s x i * spinRate G x.1 i +
    s * ((U G t s x i + W G t s x i) / G.T x.1 s x.2 true i) * leafRate G s x i

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rotation
end

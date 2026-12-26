module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain.Result

/-! The one-step terminal law. The count includes both positive and
negative orientations at all sites affected by the radial lift. See
response/passage-angle.md (5)–(6) and the finite-mesh implementation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Crossing

open MeasureTheory Finset PhaseDiagram
open Leaf (Side)
open Five.Angular (Flow)
open scoped Classical

variable {V E : Type} {S : Finset (Side E)} {B z : ℝ}
  {k c k' c' : Side E → ℝ}

def count (S : Finset (Side E)) (n : Flow (Side E)) : ℝ :=
  ∑ i ∈ S, (Arrow.total n i : ℝ)

def step (c : Side E → ℝ) (a : Side E × Fin 1) := c a.1

def tail [Fintype V] [Fintype E] (u v : E → V) (k c : Side E → ℝ) (t : E → ℝ)
    (S : Finset (Side E)) (B : ℝ) : ℝ :=
  ∑' n, Chain.law u v k (step c) t n * (if B < count S n then count S n else 0)

structure Stretch (S : Finset (Side E)) (z : ℝ) (k c k' c' : Side E → ℝ) : Prop where
  large : 256 ≤ z
  hk : 0 ≤ k
  hc : 0 ≤ c
  hk' : 0 ≤ k'
  hc' : 0 ≤ c'
  on_k : ∀ i ∈ S, z * k i / 4 ≤ k' i ∧ k' i ≤ 4 * z * k i
  on_c : ∀ i ∈ S, c i ≤ 4 * c' i ∧ c' i ≤ 4 * c i
  off : ∀ i ∉ S, k' i = k i ∧ c' i = c i

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Crossing
end

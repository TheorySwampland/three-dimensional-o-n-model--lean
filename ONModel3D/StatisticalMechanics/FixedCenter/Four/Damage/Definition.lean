module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Terminal.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Label.Definition

/-! Deterministic readings used to compare the angular gain before and
after a replacement in centerstep/stream.md (7). Logarithms are taken
only on the independent fresh sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Damage

open Finset Four.Stream
open Leaf (Side)
open Five.Angular (Z F)
open Moderate.Exchange (tableGain)

variable {N : ℕ+} {V E : Type} {m : ℕ} {C R s : ℝ} {I : Finset E}

variable (G : Graph N V E)

def Positive (y : World N V E m) : Prop :=
  (∀ i : V, 0 < ‖G.A y.1.1 i true‖) ∧ (∀ e : E, 0 < ‖y.1.2 (e,true)‖)

def fresh (i : Side E) (y : World N V E m) :=
  (Real.log ‖G.A y.1.1 (Leaf.corner G.u G.v i) true‖)^2 +
    (Real.log ‖y.1.2 (i.1,true)‖)^2

def scale (C s : ℝ) := 64 * (1 + C + 1/s)^2

variable [DecidableEq V] [DecidableEq E]

def hit (I : Finset E) (i : Side E) : Prop :=
  Leaf.corner G.u G.v i ∈ Fill.X G I ∨ i.1 ∈ I

instance (I : Finset E) (i : Side E) : Decidable (hit G I i) := by
  unfold hit
  infer_instance

variable [Fintype V] [Fintype E]

def old (t : E → ℝ) (i : Side E) (s : ℝ) (x : Snapshot N V E) :=
  1 + (Terminal.count G t i s x)^2 + ‖x.1.2 (i.1,true)‖^2 + (G.T x.1 s x.2 true i)^2

def bill (t : E → ℝ) (I : Finset E) (C s : ℝ) (j : ℕ) (x y : World N V E m) :=
  ∑ i : Side E, if hit G I i then scale C s * (old G t i s (now x j) + fresh G i y) else 0

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Damage
end

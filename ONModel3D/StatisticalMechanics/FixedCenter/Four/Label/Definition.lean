module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Arrow.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill.Definition
import Mathlib.Tactic

/-! Conditional edge labels and the support of a resampled world. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Label

open MeasureTheory ProbabilityTheory Finset Filter Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Topology

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b C K R A : ℝ}

/-- An edge can be retained only at the center in a common four-dimensional ball and bounded terminal
arrow counts on both of its branches. -/
def Eligible (C K : ℝ) (n : Flow (Side E)) (q : Base N V E) (e : E) : Prop :=
  ((∀ p : Bool, ‖q.2 (e,p)‖ ≤ C) ∧ Fill.InBall C q.2 e) ∧
    (∀ l : Bool, (Arrow.total n (e,l) : ℝ) ≤ K)

open scoped Classical in
def keep (C K R : ℝ) (n : Flow (Side E)) (ω : World N V E m) (e : E) : ℝ :=
  if Eligible C K n ω.1 e then Clip.weight R (Fill.indices {e}) ω.2 else 0

def prob [Fintype E] [DecidableEq E] (C K R : ℝ) (n : Flow (Side E)) (ω : World N V E m)
    (I : Finset E) : ℝ :=
  ∏ e, if e ∈ I then 1 - keep C K R n ω e else keep C K R n ω e

/-- Bounds on the data after replacement. -/
def Good (C R : ℝ) (ω : World N V E m) : Prop :=
  (∀ a, ‖ω.1.2 a‖ ≤ C) ∧ (∀ i, Mesh.maximum ω.2 i ≤ R)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Label
end

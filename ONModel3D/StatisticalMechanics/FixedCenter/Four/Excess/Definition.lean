module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance.Amplitude
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Integrate.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rotation.Center
import Mathlib.Tactic

/-! The two snapshot readings used to control rare terminal counts in one
real innovation direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Excess

open MeasureTheory Finset Four.Stream
open Leaf (Side)

variable {N : ℕ+} {V E : Type} {m n k : ℕ} {b C K R s θ : ℝ}
  {q : Base N V E} {ω : World N V E m} {z z' : Snapshot N V E}

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {a t : E → ℝ}

def η (b R : ℝ) := 16 * 256 * Real.exp (-(R^2/(32*b))) / R

theorem η_nonneg (b R : ℝ) (hR : 0 ≤ R) : 0 ≤ η b R := by
  unfold η
  positivity

variable (G : Graph N V E) (a : E → ℝ)

/-- Twice the tilted terminal mean. The extended profile is only used to
define the test outside the radius box. -/
def count (s : ℝ) (i : Side E) (z : Snapshot N V E) : ℝ :=
  let p := View.record G s z
  2 * Leaf.K G.u G.v (Difference.strength G p) a s (Difference.size p) i

/-- Large-count piece of a single real component of a predictable field. -/
def high (b C R s : ℝ) (rev : Bool) (i : Side E) (l : Fin 2) (z : Snapshot N V E) : ℝ :=
  if b⁻¹ < Difference.terminal G a s (View.record G s z) i then
    (Balance.region N V E (2*C) R).indicator
      (fun y => Balance.field G a rev s y (Flow.axis i l)) z
  else 0

theorem continuous_count (hs : 0 < s) (i : Side E) : Continuous (count G a s i) := by
  have hu : Continuous (fun p => Leaf.K G.u G.v (Difference.strength G p)
      a s (Difference.size p) i) :=
    continuous_iff_continuousAt.mpr fun p => (Difference.regular G a hs p).K_cont G.u G.v i
  exact continuous_const.mul (hu.comp (View.continuous_record G s))

theorem measurable_high (w : Difference.Window b (2*C) R) (hs : s ∈ Ito.slab b)
    (rev : Bool) (i : Side E) (l : Fin 2) :
    Measurable (high G a b C R s rev i l) := by
  classical
  have hu := (Difference.continuous_terminal G a (w.pos hs) i).comp (View.continuous_record G s)
  have hm := (Balance.compact_region w N V E).isClosed.measurableSet
  have hv := (Balance.continuous_field w G a hs rev (Flow.axis i l)).measurable_piecewise
    (continuousOn_const (c := (0:ℝ))) hm
  exact Measurable.ite (measurableSet_lt measurable_const hu.measurable) hv measurable_const

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Excess
end

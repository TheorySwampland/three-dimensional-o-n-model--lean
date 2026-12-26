module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Excess.Definition
import Mathlib.Tactic

/-! On the radius box the extended readings agree with the original field
and terminal count. The large part pays one power of the time horizon. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Excess

open MeasureTheory Finset Four.Stream
open Leaf (Side)

variable {N : ℕ+} {V E : Type} {m n k : ℕ} {b C K R s θ : ℝ}
  {q : Base N V E} {ω : World N V E m} {z z' : Snapshot N V E}

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {a t : E → ℝ}

variable (w : Difference.Window b (2*C) R) (G : Graph N V E) (a : E → ℝ)
  (hs : s ∈ Ito.slab b) (hz : z ∈ Balance.region N V E (2*C) R)
include w hs hz

theorem count_eq (i : Side E) :
    count G a s i z = 2 * Leaf.K G.u G.v (G.amp z.1 true) a s (G.T z.1 s z.2 true) i := by
  simp only [count,Difference.strength_record,Difference.size_record G (w.box G hs hz.1 hz.2)]

theorem high_eq (rev : Bool) (i : Side E) (l : Fin 2) :
    high G a b C R s rev i l z =
      if b⁻¹ < Difference.U G a s z i then Balance.field G a rev s z (Flow.axis i l) else 0 := by
  simp only [high,Set.indicator_of_mem hz,Difference.terminal_record G a (w.box G hs hz.1 hz.2)]

theorem count_nonneg (i : Side E) : 0 ≤ count G a s i z := by
  rw [count_eq w G a hs hz]
  exact mul_nonneg two_pos.le (Leaf.K_nonneg _ _ (Flow.amp_nonneg G _) _ (w.pos hs)
    (Difference.pos_of_box G (w.box G hs hz.1 hz.2)).nonneg i)

theorem high_le (rev : Bool) (i : Side E) (l : Fin 2) :
    |high G a b C R s rev i l z| ≤ count G a s i z := by
  rw [high_eq w G a hs hz]
  split
  · rw [count_eq w G a hs hz]
    exact (Balance.field_abs w G a hs hz rev i l).trans (mul_le_mul_of_nonneg_left
      (Leaf.terminal_le_K _ _ (Flow.amp_nonneg G _) a (w.pos hs)
        (Difference.pos_of_box G (w.box G hs hz.1 hz.2)).nonneg _) two_pos.le)
  rw [abs_zero]
  exact count_nonneg w G a hs hz i

theorem high_cost (rev : Bool) (i : Side E) (l : Fin 2) :
    |high G a b C R s rev i l z| ≤ 2*b * Difference.cost G a b s z i := by
  rw [high_eq w G a hs hz]
  split
  · next h =>
    rw [Difference.cost,min_eq_right h.le]
    exact (Balance.field_abs w G a hs hz rev i l).trans_eq (by
      have hb := w.hb
      field_simp)
  rw [abs_zero]
  exact mul_nonneg (mul_nonneg two_pos.le w.hb.le) (Balance.cost_nonneg w G a hs hz i)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Excess
end

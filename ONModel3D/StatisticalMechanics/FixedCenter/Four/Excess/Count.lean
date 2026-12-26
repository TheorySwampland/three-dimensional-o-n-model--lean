module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Excess.Field
import Mathlib.Tactic

/-! Charge the clipped first moment by the quadratic cost with one
constant error. The ordinary terminal mean uses only the center cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Excess

open MeasureTheory Finset Four.Stream
open Leaf (Side)

variable {N : ℕ+} {V E : Type} {m n k : ℕ} {b C K R s θ : ℝ}
  {q : Base N V E} {ω : World N V E m} {z z' : Snapshot N V E}

theorem horizon (w : Difference.Window b (2*C) R) : b ≤ 1 := by
  linarith only [w.hc]

theorem short (w : Difference.Window b (2*C) R) : b*C + 2*R ≤ 1/2 := by
  linarith only [w.hK8,w.hR8]

theorem first_le {u : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (hu : 0 ≤ u) :
    u ≤ u * min u b⁻¹ + 1 := by
  rcases le_total u 1 with hl | hl
  · exact hl.trans (le_add_of_nonneg_left
      (mul_nonneg hu (le_min hu (inv_nonneg.mpr hb.le))))
  have hm : 1 ≤ min u b⁻¹ := le_min hl (one_le_inv₀ hb |>.mpr hb')
  exact (le_mul_of_one_le_right hu hm).trans (le_add_of_nonneg_right zero_le_one)

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (w : Difference.Window b (2*C) R) (G : Graph N V E) (a : E → ℝ)
  (hs : s ∈ Ito.slab b) (hz : z ∈ Balance.region N V E (2*C) R)
include w hs hz

theorem count_cost (i : Side E) :
    count G a s i z ≤ 2 * Difference.cost G a b s z i + 2 + 8*C := by
  have ht := w.box G hs hz.1 hz.2
  have hn := (Difference.pos_of_box G ht).nonneg
  have h₀ := (Leaf.K_zero_le G.u G.v (Flow.amp_nonneg G z.1) (w.pos hs) hn i).trans
    (mul_le_mul (hz.1.amp G true i) (ht i).2 (hn i) w.hK)
  have hu := first_le w.hb (horizon w)
    (Leaf.terminal_nonneg G.u G.v (Flow.amp_nonneg G z.1) a (w.pos hs) hn i)
  change Difference.U G a s z i ≤ Difference.cost G a b s z i + 1 at hu
  rw [Difference.U,Leaf.terminal] at hu
  rw [count_eq w G a hs hz]
  linarith only [h₀,hu]

theorem pointwise (hL : b * Likelihood.L C K ≤ 1/2097152) (hη : η b R ≤ 1/2097152)
    (rev : Bool) (i : Side E) (l : Fin 2) :
    Likelihood.L C K * |high G a b C R s rev i l z| + η b R * count G a s i z ≤
      Difference.cost G a b s z i / 524288 + 8 * η b R * (1+C) := by
  have hc := Balance.cost_nonneg w G a hs hz i
  have ht := η_nonneg b R w.hR
  have h₁ := mul_le_mul_of_nonneg_left (high_cost w G a hs hz rev i l)
    (Likelihood.L_nonneg C K)
  have h₂ := mul_le_mul_of_nonneg_left (count_cost w G a hs hz i) ht
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hL hc,mul_le_mul_of_nonneg_right hη hc,ht]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Excess
end

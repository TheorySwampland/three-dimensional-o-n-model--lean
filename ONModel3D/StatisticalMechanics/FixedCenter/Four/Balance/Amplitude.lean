module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance.Square
import Mathlib.Tactic

/-! The full field bound also applies on the large-count part of the
trajectory. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance

open Four.Stream
open Leaf (Side)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {b K R s : ℝ} (w : Difference.Window b K R) (G : Graph N V E) (a : E → ℝ)
    {z : Snapshot N V E} (hs : s ∈ Ito.slab b) (hz : z ∈ region N V E K R)

include w hs hz

theorem field_abs (rev : Bool) (i : Side E) (l : Fin 2) :
    |field G a rev s z (Flow.axis i l)| ≤ 2 * Difference.U G a s z i := by
  have ht := w.box G hs hz.1 hz.2
  have hp := Difference.pos_of_box G ht i
  obtain ⟨h₁,h₂⟩ := Difference.slope_order G a (w.pos hs) (w.product hs) hz.1 ht i
  have hu := h₁.trans h₂
  have hv : 0 ≤ (if rev then Difference.W G a s z i else Difference.U G a s z i) ∧
      (if rev then Difference.W G a s z i else Difference.U G a s z i) ≤ Difference.U G a s z i := by
    split
    · exact ⟨h₁,h₂⟩
    exact ⟨hu,le_rfl⟩
  have h := pow_le_pow_left₀ (div_nonneg hv.1 hp.le)
    ((div_le_iff₀ hp).mpr (hv.2.trans (show Difference.U G a s z i ≤
      2 * Difference.U G a s z i * G.T z.1 s z.2 true i by
        linarith only [mul_le_mul_of_nonneg_left (ht i).1 hu]))) 2
  rw [← field_square w G a hs hz rev i] at h
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs]
  fin_cases l
  · exact (le_add_of_nonneg_right (sq_nonneg _)).trans h
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance
end

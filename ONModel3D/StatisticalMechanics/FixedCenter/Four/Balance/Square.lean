module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance.Probe
import Mathlib.Tactic

/-! Charge the squared amplitudes of both moderate-count tests to the
truncated quadratic cost. The two real components form a unit vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance

open MeasureTheory Four.Stream Finset
open Leaf (Side)

private theorem amplitude {U W T : ℝ} (hW : 0 ≤ W) (hU : W ≤ U)
    (hT : 1/2 ≤ T) : (W/T)^2 ≤ 4 * (U*U) := by
  have hp : 0 < T := by linarith
  have hv : W/T ≤ 2*U := (div_le_iff₀ hp).mpr (by
    linarith only [hU,mul_le_mul_of_nonneg_left hT (hW.trans hU)])
  exact (pow_le_pow_left₀ (div_nonneg hW hp.le) hv 2).trans_eq (by ring)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {b K R : ℝ} (w : Difference.Window b K R) (G : Graph N V E) (a : E → ℝ)
    {s : ℝ} {z : Snapshot N V E} (hs : s ∈ Ito.slab b) (hz : z ∈ region N V E K R)

include w hs hz

theorem field_square (rev : Bool) (i : Side E) :
    field G a rev s z (Flow.axis i 0) ^ 2 + field G a rev s z (Flow.axis i 1) ^ 2 =
      ((if rev then Difference.W G a s z i else Difference.U G a s z i) /
        G.T z.1 s z.2 true i)^2 := by
  have hp := (inside w G hs hz).2 i
  have he (r : ℝ) :
      (Flow.part (Flow.unit G z.1 s z.2 i) 0 * r)^2 +
        (Flow.part (Flow.unit G z.1 s z.2 i) 1 * r)^2 = r^2 := by
    rw [mul_pow,mul_pow,← add_mul,Flow.square_parts G z.1 hp,one_mul]
  cases rev <;> exact he _

theorem probe_square (rev : Bool) (i : Side E) :
    probe G a b s rev z (Flow.axis i 0) ^ 2 + probe G a b s rev z (Flow.axis i 1) ^ 2 ≤
      4 * Difference.cost G a b s z i := by
  rw [probe_eq G a w hs hz,probe_eq G a w hs hz]
  split
  · next hu =>
      have ho : orientation rev ^ 2 = 1 := by cases rev <;> norm_num [orientation]
      rw [mul_pow,mul_pow,ho,one_mul,one_mul,field_square w G a hs hz,
        Difference.cost,min_eq_left hu]
      have ht := w.box G hs hz.1 hz.2
      obtain ⟨h₁,h₂⟩ := Difference.slope_order G a (w.pos hs) (w.product hs) hz.1 ht i
      split
      · exact amplitude h₁ h₂ (ht i).1
      exact amplitude (h₁.trans h₂) le_rfl (ht i).1
  simpa using mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (cost_nonneg w G a hs hz i)

theorem probe_total (rev : Bool) :
    (∑ d, probe G a b s rev z d ^ 2) ≤
      4 * ∑ i, Difference.cost G a b s z i := by
  rw [Flow.sum_index,mul_sum]
  refine sum_le_sum fun i _ => ?_
  simpa only [probe_other, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    using probe_square w G a hs hz rev i

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance
end

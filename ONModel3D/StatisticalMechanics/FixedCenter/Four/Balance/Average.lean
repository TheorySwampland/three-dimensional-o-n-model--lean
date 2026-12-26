module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance.Result
import Mathlib.Tactic

/-! Recover a good snapshot from the cumulative cost bound. The sum of
the time weights used in the average is exactly b/2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance

open MeasureTheory Four.Stream Finset

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {b K R : ℝ} {n : ℕ} (w : Difference.Window b K R) (G : Graph N V E) (a : E → ℝ)
    {ν : Measure (World N V E (2*n))} [IsProbabilityMeasure ν]
    (h : Support K R ν) (hn : 0 < n)

include w h hn

theorem integral_total :
    (∫ ω, total G a b ω ∂ν) = ∑ j ∈ Ito.later n, ∫ ω, charge G a b j.val ω ∂ν :=
  integral_finsetSum _ fun j hj =>
    integrable_charge w G a h j.isLt.le (Ito.time_mem w.hb hn hj).1

theorem exists_charge {L : ℝ} (hL : Ito.size b n * (∫ ω, total G a b ω ∂ν) ≤ L) :
    ∃ j ∈ Ito.later n, (∫ ω, charge G a b j.val ω ∂ν) ≤ 2 * L / b := by
  have hp : (Ito.later n).Nonempty := card_pos.mp (by rw [Ito.later_card]; exact hn)
  by_contra! hf
  have he := mul_lt_mul_of_pos_left (sum_lt_sum_of_nonempty hp hf) (Ito.size_pos w.hb hn)
  rw [sum_const,nsmul_eq_mul,Ito.later_card, ← integral_total w G a h hn] at he
  have hu : Ito.size b n * ((n:ℝ) * (2 * L / b)) = L := by
    have hb := w.hb
    calc
      _ = (2 * (n:ℝ) * Ito.size b n) * L / b := by ring
      _ = L := by rw [Ito.mul_size b hn]; field_simp
  exact not_lt_of_ge hL (hu ▸ he)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance
end

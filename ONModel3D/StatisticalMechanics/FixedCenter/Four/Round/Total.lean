module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Round.Payment
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Schedule.Limit

/-! Sum the nineteen decision costs and the last pending cost. The
resulting constant is absorbed by the gap between the payment exponent
and the pressure-window target. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Round

open Moderate Scan Precise Stage

variable {N : ℕ+} {T : Type} [Fintype T] [DecidableEq T]

namespace Input

variable [Nonempty T] (B : Input N T)

theorem terminal :
    B.M * avg B.H B.P (Stage.pending B.hab B.H B.P (Fin.last 18)) ≤ amount B.u := by
  let i : Index := Fin.last 18
  have hs := B.form.terminal
  exact (mul_le_mul_of_nonneg_left (B.pending_bound (i := i) hs.1) B.band.mpos.le).trans
    (B.band.terminal (r := B.row i) hs.2)

theorem expense_le :
    B.M * expense B.hab B.H B.P B.c B.h ≤ 4000 * amount B.u := by
  rw [expense, mul_add, Finset.mul_sum]
  refine (add_le_add (Finset.sum_le_sum (fun j _ => B.cost_le j)) B.terminal).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
  push_cast
  linarith only [B.band.toTiny.pos_amount]

end Input

open Filter
open scoped Topology

theorem eventually_bound (C : ℝ) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), Tiny u ∧ C * (4000 * amount u) ≤ Pressure.goal u := by
  have h₁ := Five.Schedule.pow_zero (by norm_num : (0:ℝ) < 0.0002)
  have h₂ := (Five.Schedule.pow_zero (by norm_num : (0:ℝ) < 0.0049)).const_mul (C * 4000)
  rw [mul_zero] at h₂
  filter_upwards [self_mem_nhdsWithin,
    (show ∀ᶠ u in 𝓝[>] (0:ℝ), u ≤ 1/2 from
      (eventually_le_nhds (by norm_num : (0:ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds),
    h₁.eventually_le_const (by norm_num : (0:ℝ) < 1 / 4096), h₂.eventually_le_const one_pos]
    with u hu hs h₁ h₂
  change 0 < u at hu
  refine ⟨⟨hu, hs, h₁⟩, ?_⟩
  have he : amount u = u^(0.0049:ℝ) * Pressure.goal u := by
    rw [amount, Pressure.goal, ← Real.rpow_add hu]
    norm_num
  rw [he, ← mul_assoc, ← mul_assoc]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hu.le _) h₂

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Round
end

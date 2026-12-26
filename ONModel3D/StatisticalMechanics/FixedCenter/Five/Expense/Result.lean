module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Expense.Average
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Expense.Power
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Schedule.Time

/-! The averaged conditional allowance, including the deterministic
prefactor from the replica and interpolation estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Expense

open MeasureTheory Filter Outer Schedule
open scoped Topology

theorem bound {N : ℕ+} (hN : 10 ≤ N.val) {D C F : ℝ}
    (hD : 0 ≤ D) (hC : 0 < C) (hF : 0 < F) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (P : Table N V E),
        Network P.u P.v P.J D → (∀ e, |P.s e| ≤ t) → P.Test C t →
        Integrable (fun η => amount P F D t (P.total η)) P.γ ∧
        (1 + |Real.log t|) * (copies t : ℝ) * size t ^ 4 *
          (∫ η, amount P F D t (P.total η) ∂P.γ) ≤ B * t ^ Closure.power * Fintype.card V := by
  obtain ⟨B, hB, m, hg⟩ := Budget.bound hN hC hD
  have hc := coefficient_nonneg hD hC.le
  let A := F * (coefficient D C + B + 1)
  have hA : 0 < A := by unfold A; positivity
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 / 2 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
  refine ⟨2 * A, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hsmall, absorb (6 + m) hA.le] with t ht ht' ha
  intro V E _ _ _ P h hs hP
  change 0 < t at ht
  have ht1 := ht'.le.trans (show (1 : ℝ) / 2 ≤ 1 by norm_num)
  have hbud := hg P h ht ht'.le hs hP (level t) (noise_small ht ht1)
  obtain ⟨hi, hb⟩ := average h ht ht1 hs hP hB.le hF.le (m := m) hbud
  exact ⟨hi, ha (Nat.cast_nonneg _) hb⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Expense
end

module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Passage.Loss
import Mathlib.Tactic.Linarith

/-! Sum the thermal and curvature budgets on the interior time interval.
Each normalized thermal loss contributes at most one copy of the budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Passage

open MeasureTheory Set
open Heat (truncated)
open Transport (energy)
open Schedule (noise noise_pos)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {u v : E → V} {J s₀ : E → ℝ} {D t b h Y : ℝ}
  {d : V → ℝ} {π : Measure ((V → ℝ) × (V → ℝ))}

theorem interior_subset (ht : 0 < t) : Icc t (1-t) ⊆ Ioc (0 : ℝ) 1 :=
  fun _ hs => Ioo_subset_Ioc_self (Schedule.interior ht hs)

theorem integral_interior_le (ht : 0 < t) {f : ℝ → ℝ} (hi : IntervalIntegrable f volume 0 1)
    (hn : ∀ s, 0 ≤ f s) :
    (∫ s in Icc t (1-t), f s) ≤ ∫ s in (0 : ℝ)..1, f s := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_mono_set hi.1 (ae_of_all _ hn)
    (Filter.Eventually.of_forall fun _ hs => interior_subset ht hs)

theorem Ready.loss_nonneg (_p : Ready u v J s₀ d D t b h Y π) (s σ : ℝ) :
    0 ≤ loss π d b h s σ :=
  Heat.predictionLoss_nonneg π _ _ σ

variable (p : Ready u v J s₀ d D t b h Y π)
include p

theorem Ready.totalLoss_nonneg (N : ℕ) (s : ℝ) :
    0 ≤ totalLoss N (loss π d b h s) :=
  Passage.totalLoss_nonneg N (p.loss_nonneg s)

theorem Ready.continuous_loss {σ : ℝ} (hσ : 0 < σ) :
    Continuous (fun s => loss π d b h s σ) := by
  have := p.prob
  exact Heat.continuous_weightedLoss (Heat.weightBound_clip (p.pos.trans_le p.lower) p.box.pos)
    (Heat.regular_truncated p.cut) π hσ

theorem Ready.integrableOn_normalized (j : ℕ) :
    IntegrableOn (fun s => loss π d b h s (noise j) / (noise j)^2) (Icc t (1-t)) :=
  ((p.continuous_loss (noise_pos j)).div_const _).integrableOn_Icc

theorem Ready.integral_normalized_le (j : ℕ) :
    (∫ s in Icc t (1-t), loss π d b h s (noise j) / (noise j)^2) ≤ Y := by
  rw [integral_div, div_le_iff₀ (sq_pos_of_pos (noise_pos j)), mul_comm Y]
  exact (integral_interior_le p.pos
    ((p.continuous_loss (noise_pos j)).intervalIntegrable _ _)
    (fun s => p.loss_nonneg s _)).trans (p.thermal _ (noise_pos j))

theorem Ready.integrableOn_totalLoss (N : ℕ) :
    IntegrableOn (fun s => totalLoss N (loss π d b h s)) (Icc t (1-t)) :=
  integrable_finsetSum _ fun j _ => p.integrableOn_normalized j

theorem Ready.integral_totalLoss_le (N : ℕ) :
    (∫ s in Icc t (1-t), totalLoss N (loss π d b h s)) ≤ ((N : ℝ) + 1) * Y := by
  unfold totalLoss
  rw [integral_finsetSum _ fun j _ => p.integrableOn_normalized j]
  refine (Finset.sum_le_sum fun j _ => p.integral_normalized_le j).trans ?_
  simp [nsmul_eq_mul]

theorem Ready.integrableOn_energy :
    IntegrableOn (energy (truncated h) π) (Icc t (1-t)) :=
  p.curve.1.1.mono_set (interior_subset p.pos)

theorem Ready.integral_energy_le :
    (∫ s in Icc t (1-t), energy (truncated h) π s) ≤ Y :=
  (integral_interior_le p.pos p.curve.1 (Transport.energy_nonneg _ _)).trans p.curve.2

theorem Ready.integrableOn_sum (N : ℕ) :
    IntegrableOn (fun s => Y + energy (truncated h) π s + totalLoss N (loss π d b h s))
      (Icc t (1-t)) :=
  (continuous_const.integrableOn_Icc.add p.integrableOn_energy).add (p.integrableOn_totalLoss N)

theorem Ready.integral_sum_le (N : ℕ) :
    (∫ s in Icc t (1-t), Y + energy (truncated h) π s + totalLoss N (loss π d b h s)) ≤
      ((N : ℝ) + 3) * Y := by
  have hc : IntegrableOn (fun _ => Y) (Icc t (1-t)) := continuous_const.integrableOn_Icc
  have hce : IntegrableOn (fun s => Y + energy (truncated h) π s) (Icc t (1-t)) :=
    hc.add p.integrableOn_energy
  rw [integral_add hce (p.integrableOn_totalLoss N),
    integral_add hc p.integrableOn_energy, setIntegral_const, Real.volume_real_Icc, smul_eq_mul]
  have hl : max (1 - t - t) 0 ≤ 1 := max_le (by linarith only [p.pos]) zero_le_one
  have hb := mul_le_of_le_one_left p.nonneg hl
  linarith only [hb, p.integral_energy_le, p.integral_totalLoss_le N]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Passage
end

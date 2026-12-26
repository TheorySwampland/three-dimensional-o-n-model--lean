module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise.Level

/-! Effective information of the exact readings. Each preceding round contributes
its probability times the square root of its entrance frequency. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise

open MeasureTheory LeeYang Moderate Information Scan PhaseDiagram
open Moderate.Record (continuous_dyadicAction readings lattice ripple)
open QuantumFieldTheory.SpinField.Critical.Charge (Disc)

def physicalCost : ℝ := 2 * Real.exp 6 * toll

theorem physicalCost_pos : 0 < physicalCost :=
  mul_pos (by positivity) toll_pos

variable {N : ℕ+} {a b : Fin N} {k R : ℕ} {hab : a ≠ b} {β s h v C K : ℝ}
  {P : Plan (DyadicTorus k) R} {j : Fin R} {κ : Type} [Fintype κ]
  {D : Channel (DyadicTorus k → Spin N) κ}

namespace Model

variable (m : Model hab β s h P j v C) (hl : Level hab β s h P j v K)
  (q : Budget (priorLaw β a b k s h) (readings hab) D)
include m hl

theorem stage_bound {r : Fin R} (hr : r ≤ j) :
    let H := dyadicAction β a b k s h
    let hH := continuous_dyadicAction β a b k s h
    let B := D.rebase (priorLaw β a b k s h)
    avg H P (proposals hab hH P r B) ≤
      physicalCost * (K * Real.sqrt (v + q.strength)) * Real.sqrt (avg H P (entrance hab H P r)) := by
  intro H hH B
  let M := priorLaw β a b k s h
  let w := entrance hab H P r
  let d := avg H P w
  have hw := entrance_weight hab hH P r
  have hu (z : Disc a b) : risk hab hH P j B w (deviation M (density hab z)) ≤
      K * Real.sqrt (v + q.strength) * Real.sqrt d := by
    have hh := hl.bound D q r w hw (density hab z) (Record.density_mem hab z)
    exact hh
  have hc := proposals_le (β := β) hab B m.plane m.plane_le m.field.le m.field_le m.coins hr hu
  refine hc.trans ?_
  obtain ⟨hd,hd'⟩ := m.avg_mem hw
  have hs : d ≤ Real.sqrt d := by
    rw [Real.le_sqrt hd hd, sq]
    exact mul_le_of_le_one_right hd hd'
  have ha : (s + h) ^ 2 ≤ K * Real.sqrt (v + q.strength) :=
    m.error.trans ((Real.sqrt_le_sqrt (le_add_of_nonneg_right q.strength_nonneg)).trans
      (le_mul_of_one_le_left (Real.sqrt_nonneg _) hl.one))
  have he := mul_le_mul ha hs hd (mul_nonneg hl.pos.le (Real.sqrt_nonneg _))
  have ht := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he toll_pos.le)
    (Real.exp_pos 6).le
  change Real.exp 6 * (toll * (_ + (s + h) ^ 2 * d)) ≤
    physicalCost * (K * Real.sqrt (v + q.strength)) * Real.sqrt d
  unfold physicalCost
  linarith

theorem effective :
    info hab (continuous_dyadicAction β a b k s h) P j (D.rebase (priorLaw β a b k s h)) ≤
      physicalCost * (K * Real.sqrt (v + q.strength)) * v := by
  have hk := hl.pos
  have ht := physicalCost_pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left m.rate (by positivity :
    0 ≤ physicalCost * (K * Real.sqrt (v + q.strength))))
  rw [info_chain_prior, intensity, Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr => ?_
  rw [mul_left_comm (physicalCost * _)]
  exact mul_le_mul_of_nonneg_left (m.stage_bound hl q (Finset.mem_Iic.mp hr)) (m.coins.1 r).le

end Model

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise
end

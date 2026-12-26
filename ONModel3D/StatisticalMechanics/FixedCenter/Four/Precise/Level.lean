module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise.Uniform
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Information.Budget
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Information.Low

/-! Uniform bounds to be improved by the entropy estimate. The constant is common to
every appended family of auxiliary tests and every observable weight, including the
entrance indicators of all rounds. See center/adaptive.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise

open MeasureTheory LeeYang Moderate Information Scan PhaseDiagram
open Moderate.Record (continuous_dyadicAction readings lattice ripple)

variable {N : ℕ+} {a b : Fin N} {k R : ℕ}

structure Model (hab : a ≠ b) (β s h : ℝ) (P : Plan (DyadicTorus k) R) (j : Fin R)
    (v C : ℝ) : Prop where
  plane : 0 ≤ s
  plane_le : s ≤ 1
  field : 0 < h
  field_le : h ≤ 1
  coins : Coins P
  pos : 0 < v
  le_one : v ≤ 1
  area : ripple N k h ≤ v
  error : (s + h) ^ 2 ≤ Real.sqrt v
  rate : intensity hab (dyadicAction β a b k s h) P j ≤ v
  constant : 0 < C
  regular : Record.Regular (lattice β a b k s h) (readings hab) C (ripple N k h)

structure Level (hab : a ≠ b) (β s h : ℝ) (P : Plan (DyadicTorus k) R) (j : Fin R)
    (v K : ℝ) : Prop where
  one : 1 ≤ K
  bound : ∀ {κ : Type} [Fintype κ] (D : Channel (DyadicTorus k → Spin N) κ)
    (q : Budget (priorLaw β a b k s h) (readings hab) D) (r : Fin R)
    (w : Table (DyadicTorus k) R N), Weight hab (dyadicAction β a b k s h) P r w →
    ∀ F ∈ readings hab,
      risk hab (continuous_dyadicAction β a b k s h) P j D w (deviation (priorLaw β a b k s h) F) ≤
        K * Real.sqrt (v + q.strength) * Real.sqrt (avg (dyadicAction β a b k s h) P w)

variable {hab : a ≠ b} {β s h v C K : ℝ} {P : Plan (DyadicTorus k) R} {j : Fin R}
  {κ : Type} [Fintype κ] {D : Channel (DyadicTorus k → Spin N) κ}

theorem Level.pos (hl : Level hab β s h P j v K) : 0 < K := one_pos.trans_le hl.one

theorem Level.full_bound (hl : Level hab β s h P j v K)
    (q : Budget (priorLaw β a b k s h) (readings hab) D) {F : Spin N → ℝ} (hF : F ∈ readings hab) :
    full hab (continuous_dyadicAction β a b k s h) P j D (deviation (priorLaw β a b k s h) F) ≤
      K * Real.sqrt (v + q.strength) := by
  have hH := continuous_dyadicAction β a b k s h
  have hi := hl.bound D q j _ (one_weight (H := dyadicAction β a b k s h) hab P j) F hF
  rw [risk_one, Sweep.avg_const P hH, Real.sqrt_one, mul_one] at hi
  exact hi

namespace Model

variable (m : Model hab β s h P j v C) {r : Fin R} {w : Table (DyadicTorus k) R N}
include m

theorem avg_mem (hw : Weight hab (dyadicAction β a b k s h) P r w) :
    0 ≤ avg (dyadicAction β a b k s h) P w ∧ avg (dyadicAction β a b k s h) P w ≤ 1 := by
  have hH := continuous_dyadicAction β a b k s h
  exact ⟨m.coins.avg_nonneg _ hw.nonneg,
    m.coins.avg_bound hH (fun x ω => weight_bounded hab P r x ω hw) hw.le_one⟩

theorem crude (hw : Weight hab (dyadicAction β a b k s h) P r w)
    (D : Channel (DyadicTorus k → Spin N) κ) {F : Spin N → ℝ} (hF : F ∈ readings hab) :
    risk hab (continuous_dyadicAction β a b k s h) P j D w (deviation (priorLaw β a b k s h) F) ≤
      36 * avg (dyadicAction β a b k s h) P w := by
  have hH := continuous_dyadicAction β a b k s h
  have ht (x ω) := weight_bounded hab P r x ω hw
  have hf (x) := deviation_continuous (priorLaw β a b k s h) (m.regular.continuous F hF) x
  rw [← Sweep.avg_const_mul]
  refine m.coins.avg_mono hH
    (fun x ω => tame_mul (ht x ω) (terminal_gain_tame hab hH P j D (hf x) ω))
    (fun x ω => (ht x ω).const_mul 36) fun x ω σ => ?_
  exact (mul_le_mul_of_nonneg_left (gain_bound m.regular hF D _ x) (hw.nonneg x ω σ)).trans_eq
    (mul_comm _ _)

theorem base_level : Level hab β s h P j v (1 + 36 / Real.sqrt v) := by
  have hv := m.pos
  refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
  intro κ _ D q r w hw F hF
  obtain ⟨hd,hd'⟩ := m.avg_mem hw
  set d := avg (dyadicAction β a b k s h) P w
  have hs : d ≤ Real.sqrt d := by
    rw [Real.le_sqrt hd hd, sq]
    exact mul_le_of_le_one_right hd hd'
  have hq := q.strength_nonneg
  have h₁ : (36 : ℝ) ≤ (1 + 36 / Real.sqrt v) * Real.sqrt (v + q.strength) := by
    calc
      (36:ℝ) = 36 / Real.sqrt v * Real.sqrt v := (div_mul_cancel₀ _ (by positivity)).symm
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_left zero_le_one)
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right hq)) (by positivity) (by positivity)
  exact (m.crude hw D hF).trans (mul_le_mul h₁ hs hd (by positivity))

end Model

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise
end

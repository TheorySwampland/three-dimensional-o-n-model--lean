module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Pressure.Cost
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance.Assembly
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance.Elementary

/-! The variance estimate in moderate.md, section 五, with field cost `u ^ Q`.
The conditional estimates and the sweep itself are unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Pressure

open Filter PhaseDiagram Moderate
open Moderate.Variance (gauge pace pace_pos pace_le grip grip_pos grip_le levelBound pendantBound
  defectBound level_le_one threshold_le spread_le visit_le)

variable {N : ℕ+} {β : ℝ} {a b c : Fin N}

/-- The variance bound in a single volume, above a positive lower field. -/
def Spread (β : ℝ) (a b c : Fin N) (k : ℕ) (K u₀ h₀ ε : ℝ) : Prop :=
  ∀ h ∈ Set.Icc h₀ 1, ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ u : ℝ, 0 < u → u ≤ u₀ →
    u ^ Q = h * level β a b k s h → s ≤ u ^ (Q - 4) → u ^ 2 ≤ 4 * level β a b k s h →
      h * level β a b k s h * spread β a b c k s h ≤ K * gauge u (level β a b k s h) + ε

/-- The variance bound holds uniformly for sufficiently large tori. -/
theorem variance (hβ : 0 < β) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (hS : SweepBound hab β c) (hP : PredictionBound hab β) (hT : TailBound hab β)
    (hW : AnisotropyBound (a := a) (b := b) β c) :
    ∃ C u₀ : ℝ, 0 < C ∧ 0 < u₀ ∧ u₀ ≤ 1 ∧ ∀ h₀ ε : ℝ, 0 < h₀ → 0 < ε →
      ∀ᶠ k in atTop, Spread β a b c k C u₀ h₀ ε := by
  obtain ⟨Cs, hCs, hS⟩ := hS
  obtain ⟨Cp, hCp, hP⟩ := hP e (by norm_num [e]) (by norm_num [e])
  obtain ⟨Ct, hCt, hT⟩ := hT e (by norm_num [e]) (by norm_num [e])
  obtain ⟨Ca, hCa, hW⟩ := hW
  obtain ⟨m, hm0, hm⟩ := levelBound hab hβ.le
  obtain ⟨q, K, hq, hK, hA⟩ := pendantBound hab β a
  obtain ⟨q', K', -, -, hC⟩ := pendantBound hab β c
  have hD := defectBound hab hβ.le hca hcb
  have hr := grip_pos hq
  have hr1 := grip_le hq
  have hc := logCost_pos
  refine ⟨Cs * factor (grip q) Ct Ca Cp q' K',
    min (1/32) (min (1 / (160 * K)) (grip q ^ 4 / (logCost * 4 ^ 6))),
    mul_pos hCs (factor_pos q' K' hr hCt hCa hCp), by positivity,
    (min_le_left _ _).trans (by norm_num), fun h₀ ε hh₀ hε => ?_⟩
  have h₁ : 0 < min h₀ (grip q * (m * h₀)) := by positivity
  have hε' : 0 < ε / (Cs * (13 + 24 * q' ^ 2)) := by positivity
  filter_upwards [hP _ _ h₁ hε', hT _ _ h₁ hε', hW _ _ h₁ hε'] with k hP hT hW
  intro h hh s hs u hu hu₀ hh' hs' hl
  have hu1 : u ≤ 1/32 := hu₀.trans (min_le_left _ _)
  have hu2 : 160 * K * u ≤ 1 := by
    have := hu₀.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hu3 : logCost * 4 ^ 6 * u ≤ grip q ^ 4 := by
    have := hu₀.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hu4 : u ≤ 1 := hu1.trans (by norm_num)
  have hh0 : 0 < h := hh₀.trans_le hh.1
  have hmM := hm k s h hs.1 hs.2 hh0 hh.2
  have hM : 0 < level β a b k s h := (by positivity : 0 < m * h).trans_le hmM
  have hM1 := level_le_one β a b k s h
  set M := level β a b k s h
  have hp0 := price_pos hu hM
  have hp2 := price_half hu hu1 hM hl
  have hp1 : price u M ≤ 1 := hp2.trans (by norm_num)
  have ht := pace_pos hu hM
  have ht1 := pace_le hu hu4 hM1
  have hf := field_eq hu hM hh'
  have hhp : h ≤ price u M := by
    rw [hf]
    exact mul_le_of_le_one_left hp0.le ht1
  have hsp : s ≤ price u M := by
    refine hs'.trans ?_
    rw [show Q - 4 = 467 / 25 by norm_num [Q]]
    exact price_lower hu hu4 hM hM1
  have hL : 2 * M ≤ cap u M := le_add_of_nonneg_right hu.le
  have hL3 : cap u M ≤ 3 := by unfold cap; linarith
  have hlM := threshold_le hu hu1 hM hl
  have hlog := tail_small hu hu4 hM hM1 hl hp1 hu3
  have hhI : h ∈ Set.Icc (min h₀ (grip q * (m * h₀))) 1 := ⟨(min_le_left _ _).trans hh.1, hh.2⟩
  have hrM : min h₀ (grip q * (m * h₀)) ≤ grip q * M := by
    refine (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (le_trans ?_ hmM) hr.le)
    exact mul_le_mul_of_nonneg_left hh.1 hm0.le
  have hrL : grip q * M ≤ grip q * cap u M :=
    mul_le_mul_of_nonneg_left (by linarith) hr.le
  have hr1' : grip q * cap u M ≤ 1 := by nlinarith
  have hlogL : price u M * Real.log (2 / price u M) ^ 2 ≤ (grip q * cap u M) ^ 4 :=
    hlog.trans (pow_le_pow_left₀ (by positivity) hrL 4)
  let order := (Fintype.equivFin (DyadicTorus k)).symm
  have hl0 : 0 < pace u M ^ (1/3 : ℝ) := Real.rpow_pos_of_pos ht _
  have hact := Compare.continuous_pendant β (dyadicProjection k) a b s h
  have key := spread_le (hab := hab) (M := M) hCs.le order (by positivity)
    (hS k order s h (price u M) (pace u M ^ (1/3 : ℝ)) hs.1 hs.2 hh0 hh.2 hp0 hp1 hl0
      (by linarith)) fun n =>
    (mul_le_mul_of_nonneg_left (visit_le (q' := q') (K' := K') (L := cap u M) order n hs.1 hs.2 hh0
      hh.2 hp0 ht hf rfl hM hlM hL hq
      (sum_small hu hu4 hM hl hh' hs' hK hu2)
      (hA k s h hs.1 hs.2 hh0 hh.2) (hC k s h hs.1 hs.2 hh0 hh.2) hD hp1
      (hW h hhI s hs)
      (hP h hhI s hs _ hp0 hp2 hhp hsp _ (Record.reads_visited hab order _ hact n) (order n) c hca)
      (hT h hhI s hs _ hp0 hp2 hhp hsp _ ⟨hrM, hrL.trans hr1'⟩ hlog _
        (Record.reads_visited hab order _ hact n) (order n))
      (hT h hhI s hs _ hp0 hp2 hhp hsp _ ⟨hrM.trans hrL, hr1'⟩ hlogL _
        (Record.reads_visited hab order _ hact n) (order n))) hM.le).trans
      (total_le q' K' hu hu4 hM hM1 hl hh' hh0 hs.1 hs' hp1 hr hCt hCa hCp hε'.le)
  refine key.trans_eq ?_
  rw [mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ (by positivity)]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Pressure
end

module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance.Bound
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance.Visit

/-! The variance estimate from the estimates of the sweep and of the predictions,
research/critical-state/work/moderate.md, section 五. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance

open Filter LeeYang PhaseDiagram

variable {N : ℕ+} {a b c : Fin N} {hab : a ≠ b} {β : ℝ}

theorem level_le_one (β : ℝ) (a b : Fin N) (k : ℕ) (s h : ℝ) : level β a b k s h ≤ 1 :=
  LayerBridge.Capacity.mean_le (continuous_dyadic β a b k s h) (continuous_coordinate _ a)
    fun σ => (abs_le.mp (abs_coordinate_le (.inr 0) a σ)).2

/-- One sweep through all pendants, when each visit has the same bound. -/
theorem spread_le {k : ℕ} {s h p l C M Y : ℝ} (hC : 0 ≤ C)
    (e : Fin (Fintype.card (DyadicTorus k)) ≃ DyadicTorus k) (hM : 0 ≤ h * M)
    (hS : covariance (dyadicAction β a b k s h) (square c) (square c) ≤
      C * ∑ n, chance p (dyadicAction β a b k s h) (fun ω σ =>
        cost h p l (guess e n hab β s h l (coordinate (.inr (e n)) a) ω σ)
          (guess e n hab β s h l
            (fun η => coordinate (.inr (e n)) a η * coordinate (.inr (e n)) c η) ω σ)))
    (hY : ∀ n, M * (h * chance p (dyadicAction β a b k s h) (fun ω σ =>
        cost h p l (guess e n hab β s h l (coordinate (.inr (e n)) a) ω σ)
          (guess e n hab β s h l
            (fun η => coordinate (.inr (e n)) a η * coordinate (.inr (e n)) c η) ω σ))) ≤ Y) :
    h * M * spread β a b c k s h ≤ C * Y := by
  have hV : (0:ℝ) < Fintype.card (DyadicTorus k) := Nat.cast_pos.mpr Fintype.card_pos
  have h1 := Finset.sum_le_sum fun n (_ : n ∈ Finset.univ) => hY n
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    ← Finset.mul_sum] at h1
  rw [spread, ← mul_div_assoc, div_le_iff₀ hV]
  refine (mul_le_mul_of_nonneg_left hS hM).trans ?_
  have h2 := mul_le_mul_of_nonneg_left h1 hC
  linarith

/-- The variance estimate from the sweep, the information of sparse records and the
elementary comparisons. -/
theorem variance_of_input (hca : c ≠ a) (hS : SweepBound hab β c) (hP : PredictionBound hab β)
    (hT : TailBound hab β) (hW : AnisotropyBound (a := a) (b := b) β c)
    (hm : LevelBound β a b) (hA : PendantBound hab β a) (hC : PendantBound hab β c)
    (hD : DefectBound hab β c) : VarianceBound β a b c := by
  obtain ⟨Cs, hCs, hS⟩ := hS
  obtain ⟨Cp, hCp, hP⟩ := hP (15/31) (by norm_num) (by norm_num)
  obtain ⟨Ct, hCt, hT⟩ := hT (15/31) (by norm_num) (by norm_num)
  obtain ⟨Ca, hCa, hW⟩ := hW
  obtain ⟨m, hm0, hm⟩ := hm
  obtain ⟨q, K, hq, hK, hA⟩ := hA
  obtain ⟨q', K', -, -, hC⟩ := hC
  have hr := grip_pos hq
  have hr1 := grip_le hq
  refine ⟨Cs * factor (grip q) Ct Ca Cp q' K',
    min (1/32) (min (1 / (160 * K)) (grip q ^ 4 / (80000 * 4 ^ 6))),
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
  have hu3 : 80000 * 4 ^ 6 * u ≤ grip q ^ 4 := by
    have := hu₀.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hu4 : u ≤ 1 := hu1.trans (by norm_num)
  have hh0 : 0 < h := hh₀.trans_le hh.1
  have hmM := hm k s h hs.1 hs.2 hh0 hh.2
  have hM : 0 < level β a b k s h := (by positivity : 0 < m * h).trans_le hmM
  have hM1 := level_le_one β a b k s h
  set M := level β a b k s h with hMd
  have hp0 := price_pos hu hM
  have hp2 := price_half hu hu1 hM hl
  have hp1 : price u M ≤ 1 := hp2.trans (by norm_num)
  have ht := pace_pos hu hM
  have ht1 := pace_le hu hu4 hM1
  have hf := field_eq hM hh'
  have hhp : h ≤ price u M := by
    rw [hf]
    exact mul_le_of_le_one_left hp0.le ht1
  have hsp : s ≤ price u M := hs'.trans
    ((pow_le_pow_of_le_one hu.le hu4 (by norm_num)).trans (le_price hu hM hM1))
  have hL := cap_ge hu hM
  have hL3 := cap_le hu hM hM1 hp1
  have hlM := threshold_le hu hu1 hM hl
  have hlog := tail_small hu hu4 hM hl hp1 hu3
  have hhI : h ∈ Set.Icc (min h₀ (grip q * (m * h₀))) 1 := ⟨(min_le_left _ _).trans hh.1, hh.2⟩
  have hrM : min h₀ (grip q * (m * h₀)) ≤ grip q * M := by
    refine (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (le_trans ?_ hmM) hr.le)
    exact mul_le_mul_of_nonneg_left hh.1 hm0.le
  have hrL : grip q * M ≤ grip q * cap u M :=
    mul_le_mul_of_nonneg_left (by linarith) hr.le
  have hr1' : grip q * cap u M ≤ 1 := by nlinarith
  have hlogL : price u M * Real.log (2 / price u M) ^ 2 ≤ (grip q * cap u M) ^ 4 :=
    hlog.trans (pow_le_pow_left₀ (by positivity) hrL 4)
  let e := (Fintype.equivFin (DyadicTorus k)).symm
  have hl0 : 0 < pace u M ^ (1/3 : ℝ) := Real.rpow_pos_of_pos ht _
  have hact := Compare.continuous_pendant β (dyadicProjection k) a b s h
  have key := spread_le (hab := hab) (M := M) hCs.le e (by positivity)
    (hS k e s h (price u M) (pace u M ^ (1/3 : ℝ)) hs.1 hs.2 hh0 hh.2 hp0 hp1 hl0
      (by linarith)) fun n =>
    (mul_le_mul_of_nonneg_left (visit_le (q' := q') (K' := K') (L := cap u M) e n hs.1 hs.2 hh0
      hh.2 hp0 ht hf rfl hM hlM hL hq
      (sum_small hu hu4 hM hl hh' hs' hK hu2)
      (hA k s h hs.1 hs.2 hh0 hh.2) (hC k s h hs.1 hs.2 hh0 hh.2) hD hp1
      (hW h hhI s hs)
      (hP h hhI s hs _ hp0 hp2 hhp hsp _ (Record.reads_visited hab e _ hact n) (e n) c hca)
      (hT h hhI s hs _ hp0 hp2 hhp hsp _ ⟨hrM, hrL.trans hr1'⟩ hlog _
        (Record.reads_visited hab e _ hact n) (e n))
      (hT h hhI s hs _ hp0 hp2 hhp hsp _ ⟨hrM.trans hrL, hr1'⟩ hlogL _
        (Record.reads_visited hab e _ hact n) (e n))) hM.le).trans
      (total_le q' K' hu hu4 hM hM1 hl hh' hh0 hs.1 hs' hp1 hr hCt hCa hCp hε'.le)
  refine key.trans_eq ?_
  rw [mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ (by positivity)]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance
end

module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Low.Slot

/-! The endpoint moment of order 2000, for the same protocol and the same
segments as the static high-order bound. The kept event can use all reports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset MeasureTheory Report Deficit.Subspace

variable {Ω V : Type} [MeasurableSpace Ω] {K n : ℕ} {P : Protocol V K}
    {q : V → Ω → ℝ} {μ : Measure Ω}
    {X Y : Record K → ℝ} {z y d : ℝ}

theorem norm_transfer (hq : Regular q μ) (hn : 1 ≤ n) (hz : 0 ≤ z) (hy : 0 ≤ y)
    (hd : 0 ≤ d) (h : ∀ ξ, X ξ ^ 2 ≤ z*Y ξ)
    (hY : P.mean q μ (fun ξ => Y ξ ^ n) ≤ y^n) (he : z*y ≤ d^2) :
    P.norm q μ ((2*n:ℕ):ℝ) X ≤ d := by
  have h₁ : P.mean q μ (fun ξ => |X ξ| ^ ((2*n:ℕ):ℝ)) ≤ d^(2*n) := by
    have h₂ (ξ) : |X ξ| ^ ((2*n:ℕ):ℝ) ≤ z^n * Y ξ ^ n := by
      rw [Real.rpow_natCast,pow_mul,sq_abs,← mul_pow]
      exact pow_le_pow_left₀ (sq_nonneg _) (h ξ) _
    refine (P.mean_le_mean hq h₂).trans ?_
    rw [P.mean_const_mul,pow_mul]
    refine (mul_le_mul_of_nonneg_left hY (by positivity : 0 ≤ z^n)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) he _
  have h₀ : 0 ≤ P.mean q μ (fun ξ => |X ξ| ^ ((2*n:ℕ):ℝ)) := by
    rw [P.mean_weight]
    exact sum_nonneg fun ξ _ => mul_nonneg (by positivity) (P.probability_nonneg hq ξ)
  refine (Real.rpow_le_rpow h₀ h₁ (by positivity : (0:ℝ) ≤ 1/((2*n:ℕ):ℝ))).trans_eq ?_
  rw [← Real.rpow_natCast_mul hd,mul_one_div_cancel (by positivity : ((2*n:ℕ):ℝ) ≠ 0),Real.rpow_one]

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {i j : Fin N} {R r : ℕ} {A s w C B u : ℝ}

theorem low_power (hr : 1 ≤ r) (hu : 0 < u) (hu' : u ≤ 1)
    (e : Fin r) (T : Finset (Fin r)) :
    (r:ℝ)^(12*C+7) * Cap.factor e (u^(1/4:ℝ)) T * (r:ℝ)^(6*B+2) ≤
      ((r:ℝ)^(6*C+3*B+9/2) * Cap.factor e (u^(1/25:ℝ)) T) ^ 2 := by
  have hr₀ : (0:ℝ) < r := Nat.cast_pos.mpr hr
  rw [mul_right_comm,← Real.rpow_add hr₀,mul_pow,← Real.rpow_mul_natCast hr₀.le]
  have he : (6*C+3*B+9/2)*((2:ℕ):ℝ) = 12*C+7+(6*B+2) := by push_cast; ring
  rw [he]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold Cap.factor
  split_ifs
  · rw [← Real.rpow_mul_natCast hu.le]
    exact Real.rpow_le_rpow_of_exponent_ge hu hu' (by norm_num)
  · norm_num

theorem small {P : Protocol ↥(slab s w R) K} {v : Interval K}
    {ζ : Record K → SpinConfiguration N → ℝ}
    (h : Setting β ν i j) (hY : 1 ≤ unit i j ν R) (hh : Region s w A R r v.1)
    (hz : Prior i j ν A C R r) (hs : Screened P (signal i j _) (past N v.1) (v.2.2.val+1) ζ)
    (hB : 0 ≤ B) (hp : Price i j ν A R r (2*500) v.1 (slab s w R) B) :
    Small i j ν P A R r v (6*C+3*B+9/2) := by
  intro G hm hi e t u hu hu' T hT
  have hq := hs.signal.regular ν.toMeasure
  have hg := weight_of_indicator hm hi
  have hR : (0:ℝ) < R := Nat.cast_pos.mpr ((by norm_num : 1 ≤ 16).trans hh.radius)
  have hu₀ := (by positivity : (0:ℝ) < 1/R).trans_le hu
  have h₁ (ξ) := low_slot (ξ := ξ) h hY hh hz hs le_rfl (by norm_num : 1 ≤ 500) hg hT hu hu' e t
  simp_rw [mul_right_comm _ (budget P _ _ _ _ _ _ _ _ _ _)] at h₁
  have h₂ := hp.mean_budget (P := P) (l := v.2.2.val+1) hq (by norm_num) hh.large hB
  have h₃ : ((2*(2*500):ℕ):ℝ) = 2000 := by norm_num
  rw [← h₃]
  exact norm_transfer hq (by norm_num) (by unfold Cap.factor; split_ifs <;> positivity)
    (by positivity) (by unfold Cap.factor; split_ifs <;> positivity)
    h₁ h₂ (low_power hh.order hu₀ hu' e T)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end

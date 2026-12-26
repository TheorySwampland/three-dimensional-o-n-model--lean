module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge.Spacing

/-! The last layer for charging. Omitting the last sixty ratios leaves a fixed power of
the ratio in the bound and enough space for the translations of every earlier layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge

open Finset
open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Cumulant (ball)
open Cumulant.Model (sites IsFace ht_ball)

variable {ι : Type} [DecidableEq ι] {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {x : ι → Site} {X : ι → SpinConfiguration N → ℝ} {B : ι → ℝ}
  {D U : Finset ι} {i : ι} {r g v K : ℕ} {n : Normal}

open Table.Layer (upper)
open Cumulant.Model (Param)

variable {P : Param} {M R ε : ℝ} {J l : ℕ}

/-- The final level is within a bounded number of scale ratios of the target. -/
structure Levels (M R : ℝ) (J : ℕ) : Prop where
  base : 1 < M
  low : M^J ≤ R
  high : R ≤ M^61 * M^J
  room : ∀ j ∈ Icc 1 J, M^60 * M^j ≤ R

theorem exists_levels (hM : 1 < M) (hR : 1 ≤ R) : ∃ J, Levels M R J := by
  obtain ⟨t,ht,ht'⟩ := exists_nat_pow_near hR hM
  exact ⟨t-60,hM,(pow_le_pow_right₀ hM.le (by omega)).trans ht,
    ht'.le.trans (by rw [← pow_add]; exact pow_le_pow_right₀ hM.le (by omega)),
    fun j hj => by
      rw [← pow_add]
      obtain ⟨h₁,h₂⟩ := mem_Icc.1 hj
      exact (pow_le_pow_right₀ hM.le (by omega)).trans ht⟩

theorem Levels.low_at (h : Levels M R J) (hl : l ≤ J) : M^l ≤ R :=
  (pow_le_pow_right₀ h.base.le hl).trans h.low

theorem Levels.upper (h : Levels M R J) (hl : l ∈ Icc 1 J)
    {e : ℕ} (he : e ≤ 30) (hε : ε ≤ 1/2) : upper M R ε e l ≤ R := by
  have hm := zero_lt_one.trans h.base
  have hr := h.low_at (mem_Icc.1 hl).2
  have hq : 1 ≤ R / M^l := (one_le_div (by positivity)).2 hr
  have hq₀ := zero_lt_one.trans_le hq
  have h₁ : M^60 ≤ R / M^l := (le_div_iff₀ (by positivity)).2 (h.room l hl)
  have h₂ : M^e ≤ (R / M^l)^(1/2:ℝ) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [← pow_mul, ← Real.rpow_mul_natCast hq₀.le, show (1/2:ℝ)*((2:ℕ):ℝ) = 1 by norm_num,
      Real.rpow_one]
    exact (pow_le_pow_right₀ h.base.le (by omega)).trans h₁
  have h₃ := Real.rpow_le_rpow_of_exponent_le hq hε
  unfold Table.Layer.upper
  rw [mul_right_comm, ← le_div_iff₀ (by positivity)]
  exact (mul_le_mul h₂ h₃ (by positivity) (by positivity)).trans_eq
    (by rw [← Real.rpow_add hq₀, show (1/2:ℝ) + 1/2 = 1 by norm_num, Real.rpow_one])

theorem Levels.room_le (h : Levels P.M P.L P.J) (hp : P.Fits) (he : P.ε ≤ 1/4)
    (hl : l ∈ Icc 1 P.J) : (Merge.room P l : ℝ) ≤ P.L / P.M := by
  have hm := hp.M_pos
  have hx : 1 ≤ P.L / P.M^l := (one_le_div (by positivity)).2 (h.low_at (mem_Icc.1 hl).2)
  refine (room_bound hp l).trans ((le_div_iff₀ hm).2 ?_)
  refine le_trans (le_of_eq ?_) (h.upper hl (e := 27) (by norm_num)
    (show P.ε * ((2:ℕ):ℝ) ≤ 1/2 by push_cast; linarith))
  rw [Param.ratio, max_eq_right hx, Table.Layer.upper,
    Real.rpow_mul_natCast (zero_le_one.trans hx)]
  ring

/-- A level used for charging is strictly below the scale. -/
theorem Levels.lt (h : Levels M R J) (hl : 1 ≤ J) : M^J < R := by
  have h₁ : 1 < M^60 := one_lt_pow₀ h.base (by decide)
  have hm := zero_lt_one.trans h.base
  exact (lt_mul_of_one_lt_left (by positivity) h₁).trans_le (h.room J (mem_Icc.2 ⟨hl,le_rfl⟩))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge
end

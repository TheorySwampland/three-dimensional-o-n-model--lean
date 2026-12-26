module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge.Plain
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Scale

/-! Space for the three regeneration steps, for layers at least sixty scale ratios below
the final scale. All constants are independent of the component size. -/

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

open Cumulant.Model (Param)

variable {P : Param}

theorem base_ge (h : P.Fits) : (24:ℝ) ≤ P.M := by
  exact_mod_cast (show 24 ≤ P.M by have := h.d; have := h.label; omega)

theorem base_one (h : P.Fits) : (1:ℝ) ≤ P.M := by linarith [base_ge h]

theorem labels_le (h : P.Fits) : (P.d:ℝ) ≤ P.M := by
  exact_mod_cast (show P.d ≤ P.M by have := h.label; omega)

theorem order_le (h : P.Fits) : (P.K:ℝ) ≤ P.M := by
  have h₁ : P.K ≤ P.K^2 := Nat.le_self_pow (by norm_num) _
  exact_mod_cast (show P.K ≤ P.M by have := h.order; omega)

theorem gap_ge (h : P.Fits) (l : ℕ) : 1 ≤ P.gap l :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (base_one h)) (one_le_pow₀ (base_one h))) (h.power l)

theorem reach_bound (h : P.Fits) (l : ℕ) :
    (reach P l : ℝ) ≤ 32 * P.gap l * (P.M:ℝ)^4 := by
  have hb := base_one h
  have hd := labels_le h
  have hk := order_le h
  have h₁ : (⌈P.gap l⌉₊ : ℝ) ≤ 2 * P.gap l := by
    linarith [Nat.ceil_lt_add_one (gap_pos h l).le, gap_ge h l]
  have h₂ : (P.d:ℝ) * P.K + 1 ≤ 2 * (P.M:ℝ)^2 := by
    have h₃ := mul_le_mul hd hk (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    nlinarith
  have hg := gap_pos h l
  unfold reach travel
  push_cast
  calc _ ≤ 4 * (2 * (2 * P.gap l) * (2 * (P.M:ℝ)^2)) * (P.M:ℝ)^2 := by gcongr
    _ = _ := by ring

theorem room_bound (h : P.Fits) (l : ℕ) :
    (room P l : ℝ) ≤ P.M^26 * P.M^l * (P.ratio l ^ P.ε)^2 := by
  let Y := (P.M:ℝ)^24 * P.M^l * (P.ratio l ^ P.ε)^2
  have hb := base_one h
  have hm := h.M_pos
  have hq := h.power l
  have hy : 1 ≤ Y := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb) (one_le_pow₀ hb)) (one_le_pow₀ hq)
  have hd : 1 ≤ divisor P l := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb) hq
  have h₁ : (reach P l : ℝ) * divisor P l ≤ 32 * Y := by
    refine (mul_le_mul_of_nonneg_right (reach_bound h l) (zero_le_one.trans hd)).trans_eq ?_
    unfold Y Param.gap divisor
    ring
  have h₂ : (reach P l : ℝ) ≤ 32 * Y :=
    (le_mul_of_one_le_right (by positivity) hd).trans h₁
  have h₃ : (margin P l : ℝ) ≤ 32 * Y + 2 := by
    unfold margin
    rw [Nat.cast_add, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one
      (mul_nonneg (Nat.cast_nonneg (reach P l)) (zero_le_one.trans hd))]
  have h₄ : (P.M:ℝ) * P.M^l ≤ Y := by
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hq))
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hb (by norm_num)) (by positivity)
  have h₅ : (radius P l : ℝ) ≤ 3 * Y := by
    unfold radius
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (labels_le h)
      (by positivity)).trans h₄) (by norm_num)
  have h₆ := (le_mul_of_one_le_left (show 0 ≤ (P.M:ℝ)^l by positivity) hb).trans h₄
  have he : (room P l : ℝ) ≤ 434 * Y := by
    unfold room
    push_cast
    linarith
  refine he.trans ((mul_le_mul_of_nonneg_right (show (434:ℝ) ≤ (P.M:ℝ)^2 by
    nlinarith [base_ge h]) (zero_le_one.trans hy)).trans_eq ?_)
  unfold Y
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge
end

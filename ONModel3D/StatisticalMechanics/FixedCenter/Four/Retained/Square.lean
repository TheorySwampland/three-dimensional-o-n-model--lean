module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Retained.Basic

/-! On each retained strand the word divisor cancels the radius denominator. The terminal response is then squared exactly by the moderate-count cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Retained

open Finset MeasureTheory Real
open Four.Stream (Graph Base Snapshot Profile Table)
open Rotation (rate U W)
open Velocity (radius)
open Word (floorSize)
open PhaseDiagram
open LeeYang (prior)
open Leaf (Side corner)
open scoped ENNReal NNReal ComplexConjugate Topology

variable {N : ℕ+} {V E : Type} (G : Graph N V E)

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

variable (u : E → ℝ) {t b s K : ℝ} {x : Snapshot N V E} {i : Side E}

theorem primary_le (ht : Word.Small t) (hs : 0 < s) (hK : 1 ≤ K)
    (hq : Flow.Bounded K x.1) (h : ¬ J G u t b s x i) (p : Bool) :
    |Word.divisor G p false t x i * Velocity.coeff G u s p false x i| ≤
      K * U G u s x i := by
  have hr := (not_J G u h).2 p
  have hp := ht.floor_pos.trans_le hr
  have he : Word.divisor G p false t x i = radius G p true x i := max_eq_left hr
  have hv : radius G p false x i ≤ K := by
    refine (Velocity.radius_le G hq p false i).trans ?_
    cases p
    · exact le_rfl
    exact hK
  rw [he, abs_of_nonneg (mul_nonneg hp.le (Velocity.coeff_nonneg G u hs _ _ _ _))]
  simp only [Velocity.coeff, Bool.false_eq_true, ↓reduceIte]
  rw [mul_left_comm, mul_div_cancel₀ _ hp.ne', mul_comm]
  exact mul_le_mul_of_nonneg_right hv (Velocity.U_nonneg G u hs x i)

theorem divisor_le (ht : Word.Small t) (hs : 0 < s)
    (hK : 1 ≤ K) (hsk : s*K ≤ 1) (hq : Flow.Bounded K x.1)
    (hT : ∀ j, G.T x.1 s x.2 true j ∈ Set.Icc (1/2:ℝ) 2)
    (h : ¬ J G u t b s x i) (p k : Bool) :
    |Word.divisor G p k t x i * Velocity.coeff G u s p k x i| ≤
      4 * K * U G u s x i := by
  have hu := Velocity.U_nonneg G u hs x i
  cases k
  · refine (primary_le G u ht hs hK hq h p).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith only [hK]) hu
  simp only [Word.divisor, ↓reduceIte, one_mul]
  refine (Velocity.shifted_bound G u hs hsk hq hT p i).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hsk.trans hK) (by norm_num)) hu

theorem strand_le (ht : Word.Small t) (hb : 0 < b) (hs : 0 < s)
    (hK : 1 ≤ K) (hsk : s*K ≤ 1) (hq : Flow.Bounded K x.1)
    (hT : ∀ j, G.T x.1 s x.2 true j ∈ Set.Icc (1/2:ℝ) 2)
    (p k : Bool) (i : Side E) :
    (Word.divisor G p k t x i * cutoff G u t b s p k (View.record G s x) i)^2 ≤
      16 * K^2 * Difference.cost G u b s x i := by
  rw [cutoff_record]
  split
  · rw [mul_zero, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by positivity) (cost_nonneg G u hb hs x i)
  next h =>
    rw [cost_eq G u (not_J G u h).1, ← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (divisor_le G u ht hs hK hsk hq hT h p k) 2).trans_eq ?_
    ring

theorem square_le (ht : Word.Small t) (hb : 0 < b) (hs : 0 < s)
    (hK : 1 ≤ K) (hsk : s*K ≤ 1) (hq : Flow.Bounded K x.1)
    (hT : ∀ j, G.T x.1 s x.2 true j ∈ Set.Icc (1/2:ℝ) 2)
    (p k : Bool) :
    Word.square G s t p k (cutoff G u t b s p k) x ≤
      16 * K^2 * ∑ i, Difference.cost G u b s x i := by
  rw [Word.square, Finset.mul_sum]
  exact sum_le_sum fun i _ => strand_le G u ht hb hs hK hsk hq hT p k i

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Retained
end

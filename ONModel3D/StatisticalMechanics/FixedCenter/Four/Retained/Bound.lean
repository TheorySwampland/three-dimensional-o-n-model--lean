module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Retained.Mean

/-! Combine a common signed bound on the four retained terms with the exact exceptional contribution. -/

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

variable (u : E → ℝ) {t b s K : ℝ} {ν : Measure (Snapshot N V E)} [IsFiniteMeasure ν]

theorem bound (ht : Word.Small t) (hb : 0 < b) (hs : 0 < s)
    (hK : 1 ≤ K) (hsk : s*K ≤ 1)
    (hq : ∀ᵐ x ∂ν, Flow.Bounded K x.1)
    (hT : ∀ᵐ x ∂ν, ∀ i, G.T x.1 s x.2 true i ∈ Set.Icc (1/2:ℝ) 2)
    {A B : ℝ} (hA : 0 ≤ A)
    (h : ∀ p k, |∫ x, Word.weighted G s p k (cutoff G u t b s p k) x ∂ν| ≤
      A * (∫ x, Word.square G s t p k (cutoff G u t b s p k) x ∂ν) + B) :
    |∫ x, ∑ i, rate G u s x i ∂ν| ≤
      64 * K ^ 2 * A * (∫ x, ∑ i, Difference.cost G u b s x i ∂ν) +
      4 * B + 8 * (∫ x, ∑ i, remainder G u t b s x i ∂ν) := by
  have he (p k) := (h p k).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (integral_square_le G u ht hb hs hK hsk hq hT p k) hA) B)
  refine (integral_error G u t b hs hsk hq hT).trans (add_le_add_left ?_ _)
  refine (sum_le_sum fun p _ => sum_le_sum fun k _ => he p k).trans_eq ?_
  rw [Fintype.sum_bool,Fintype.sum_bool]
  ring

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [IsFiniteMeasure ν] in
theorem power_le (ht : Word.Small t) (hK : 1 ≤ K) (hK' : K ≤ t ^ (-0.00001 : ℝ)) :
    64 * K ^ 2 * (72 * Word.multiplier t) ≤ 4608 * t ^ (0.00015:ℝ) := by
  have h := pow_le_pow_left₀ (zero_le_one.trans hK) hK' 2
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 64))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 72) ht.multiplier_pos.le)).trans ?_
  rw [Word.multiplier, ← Real.rpow_mul_natCast ht.pos.le, mul_mul_mul_comm,
    ← Real.rpow_add ht.pos, show (64:ℝ) * 72 = 4608 by norm_num]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge ht.pos ht.unit (by norm_num)) (by norm_num)

theorem bound_small (ht : Word.Small t) (hb : 0 < b) (hs : 0 < s)
    (hK : 1 ≤ K) (hsk : s*K ≤ 1)
    (hq : ∀ᵐ x ∂ν, Flow.Bounded K x.1)
    (hT : ∀ᵐ x ∂ν, ∀ i, G.T x.1 s x.2 true i ∈ Set.Icc (1/2:ℝ) 2)
    (hK' : K ≤ t ^ (-0.00001 : ℝ)) {B : ℝ}
    (h : ∀ p k, |∫ x, Word.weighted G s p k (cutoff G u t b s p k) x ∂ν| ≤
      72 * Word.multiplier t * (∫ x, Word.square G s t p k (cutoff G u t b s p k) x ∂ν) + B) :
    |∫ x, ∑ i, rate G u s x i ∂ν| ≤
      4608 * t ^ (0.00015:ℝ) * (∫ x, ∑ i, Difference.cost G u b s x i ∂ν) +
      4 * B + 8 * (∫ x, ∑ i, remainder G u t b s x i ∂ν) := by
  have hp : 0 ≤ 72 * Word.multiplier t := mul_nonneg (by norm_num) ht.multiplier_pos.le
  refine (bound G u ht hb hs hK hsk hq hT hp h).trans ?_
  exact add_le_add_left (add_le_add_left
    (mul_le_mul_of_nonneg_right (power_le ht hK hK') (integral_nonneg fun x =>
      sum_nonneg fun i _ => cost_nonneg G u hb hs x i)) _) _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Retained
end

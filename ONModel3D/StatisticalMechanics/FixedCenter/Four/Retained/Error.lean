module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Retained.Square

/-! Discarded contributions are controlled by the exact primed-to-unprimed ratios. This step incurs no factor of the central cutoff. -/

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

theorem observe_le (hs : 0 < s) (p k : Bool) (x : Snapshot N V E) (i : Side E) :
    |Velocity.coeff G u s p k x i * Word.observe G s (Velocity.word G p k i) x| ≤
      Velocity.coeff G u s p k x i := by
  have h := Velocity.coeff_nonneg G u hs p k x i
  rw [abs_mul, abs_of_nonneg h]
  exact mul_le_of_le_one_right h (Word.observe_le G s _ x)

theorem rate_bound (hs : 0 < s) (hsk : s*K ≤ 1) (hq : Flow.Bounded K x.1)
    (hT : ∀ j, G.T x.1 s x.2 true j ∈ Set.Icc (1/2:ℝ) 2) (i : Side E) :
    |rate G u s x i| ≤ 8 * (factor G x i * U G u s x i) := by
  have hh (p : Bool) : Velocity.coeff G u s p true x i ≤ 4 * U G u s x i := by
    refine (le_abs_self _).trans ((Velocity.shifted_bound G u hs hsk hq hT p i).trans ?_)
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by norm_num) hsk) (Velocity.U_nonneg G u hs x i)
  rw [Velocity.rate_eq, factor_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun p _ => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun k _ => observe_le G u hs p k x i)).trans ?_
  simp only [Fintype.sum_bool]
  linarith only [hh true, hh false, Velocity.coeff_nonneg G u hs true false x i,
    Velocity.coeff_nonneg G u hs false false x i]

theorem error_le (t b : ℝ) (hs : 0 < s) (hsk : s*K ≤ 1) (hq : Flow.Bounded K x.1)
    (hT : ∀ j, G.T x.1 s x.2 true j ∈ Set.Icc (1/2:ℝ) 2) (i : Side E) :
    |rate G u s x i - ∑ p, ∑ k, cutoff G u t b s p k (View.record G s x) i *
      Word.observe G s (Velocity.word G p k i) x| ≤ 8 * remainder G u t b s x i := by
  by_cases h : J G u t b s x i
  · simpa only [cutoff_record, remainder, ite_eq_left h, zero_mul, sum_const_zero, sub_zero]
      using rate_bound G u hs hsk hq hT i
  simp only [cutoff_record, remainder, ite_eq_right h, Velocity.rate_eq, sub_self, abs_zero,
    mul_zero, le_refl]

theorem sum_error_le (t b : ℝ) (hs : 0 < s) (hsk : s*K ≤ 1) (hq : Flow.Bounded K x.1)
    (hT : ∀ j, G.T x.1 s x.2 true j ∈ Set.Icc (1/2:ℝ) 2) :
    |(∑ i, rate G u s x i) -
      ∑ p, ∑ k, Word.weighted G s p k (cutoff G u t b s p k) x| ≤
      8 * ∑ i, remainder G u t b s x i := by
  have he : (∑ i, ∑ p, ∑ k, cutoff G u t b s p k (View.record G s x) i *
      Word.observe G s (Velocity.word G p k i) x) =
      ∑ p, ∑ k, Word.weighted G s p k (cutoff G u t b s p k) x := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [← he, ← sum_sub_distrib, mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => error_le G u t b hs hsk hq hT i)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Retained
end

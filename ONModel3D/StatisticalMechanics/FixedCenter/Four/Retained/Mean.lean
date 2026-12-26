module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Retained.Integrable

/-! Mean square and remainder bounds under any finite sample law on the prescribed support. -/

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

theorem integrable_square (ht : Word.Small t) (hb : 0 < b) (hs : 0 < s)
    (hK : 1 ≤ K) (hsk : s*K ≤ 1)
    (hq : ∀ᵐ x ∂ν, Flow.Bounded K x.1)
    (hT : ∀ᵐ x ∂ν, ∀ i, G.T x.1 s x.2 true i ∈ Set.Icc (1/2:ℝ) 2) (p k : Bool) :
    Integrable (Word.square G s t p k (cutoff G u t b s p k)) ν := by
  have hc := integrable_finsetSum univ fun i _ => integrable_cost G u hb hs hq hT i
  refine (hc.const_mul (16*K^2)).mono' (measurable_square G u t b hs p k).aestronglyMeasurable ?_
  filter_upwards [hq,hT] with x hq' hT'
  rw [Real.norm_of_nonneg (Word.square_nonneg _ _ _ _ _ _ _)]
  exact square_le G u ht hb hs hK hsk hq' hT' p k

theorem integral_square_le (ht : Word.Small t) (hb : 0 < b) (hs : 0 < s)
    (hK : 1 ≤ K) (hsk : s*K ≤ 1)
    (hq : ∀ᵐ x ∂ν, Flow.Bounded K x.1)
    (hT : ∀ᵐ x ∂ν, ∀ i, G.T x.1 s x.2 true i ∈ Set.Icc (1/2:ℝ) 2) (p k : Bool) :
    (∫ x, Word.square G s t p k (cutoff G u t b s p k) x ∂ν) ≤
      16 * K^2 * (∫ x, ∑ i, Difference.cost G u b s x i ∂ν) := by
  rw [← integral_const_mul]
  refine integral_mono_ae (integrable_square G u ht hb hs hK hsk hq hT p k)
    ((integrable_finsetSum _ fun i _ => integrable_cost G u hb hs hq hT i).const_mul _) ?_
  filter_upwards [hq,hT] with x hq' hT' using square_le G u ht hb hs hK hsk hq' hT' p k

theorem integral_error (t b : ℝ) (hs : 0 < s) (hsk : s*K ≤ 1)
    (hq : ∀ᵐ x ∂ν, Flow.Bounded K x.1)
    (hT : ∀ᵐ x ∂ν, ∀ i, G.T x.1 s x.2 true i ∈ Set.Icc (1/2:ℝ) 2) :
    |∫ x, ∑ i, rate G u s x i ∂ν| ≤
      (∑ p, ∑ k, |∫ x, Word.weighted G s p k (cutoff G u t b s p k) x ∂ν|) +
      8 * ∫ x, ∑ i, remainder G u t b s x i ∂ν := by
  let F (x : Snapshot N V E) := ∑ i, rate G u s x i
  let H (p k : Bool) := Word.weighted G s p k (cutoff G u t b s p k)
  let M (x : Snapshot N V E) := ∑ p, ∑ k, H p k x
  let R (x : Snapshot N V E) := ∑ i, remainder G u t b s x i
  have hi : Integrable F ν :=
    integrable_finsetSum _ fun i _ => Velocity.integrable_rate G u hs hq hT i
  have hj (p k) : Integrable (H p k) ν := integrable_weighted G u t b hs hq hT p k
  have hl : Integrable M ν :=
    integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun k _ => hj p k
  have hr : Integrable R ν :=
    integrable_finsetSum _ fun i _ => integrable_remainder G u t b hs hq hT i
  have he : |(∫ x, F x ∂ν) - ∫ x, M x ∂ν| ≤ 8 * ∫ x, R x ∂ν := by
    rw [← integral_sub hi hl, ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans
      (integral_mono_ae (hi.sub hl).abs (hr.const_mul _) ?_)
    filter_upwards [hq,hT] with x hq' hT' using sum_error_le G u t b hs hsk hq' hT'
  have hm : |∫ x, M x ∂ν| ≤ ∑ p, ∑ k, |∫ x, H p k x ∂ν| := by
    unfold M
    rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun k _ => hj p k]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
    rw [integral_finsetSum _ fun k _ => hj p k]
    exact abs_sum_le_sum_abs _ _
  exact (sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans he)).trans
    (add_le_add_left hm _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Retained
end

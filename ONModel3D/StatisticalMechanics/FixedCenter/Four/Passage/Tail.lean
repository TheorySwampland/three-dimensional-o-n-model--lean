module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Passage.Disk
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Crossing.Split
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Count.Result
import Mathlib.Tactic

/-! Site tails are monotone in their threshold. Splitting among the
incident sides bounds them by a finite sum of integrable single tails. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Passage

open MeasureTheory Four.Stream Finset
open Leaf (Side)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph N V E) (u : E → ℝ) {s B B' : ℝ}

theorem tail_nonneg (hs : 0 < s) (B : ℝ) (j : Spot.Site V E) (x : Snapshot N V E) :
    0 ≤ Spot.tail G u s B j x := Count.nonneg_block G u hs B x (Spot.ends G j)

theorem tail_measurable (s B : ℝ) (j : Spot.Site V E) : Measurable (Spot.tail G u s B j) :=
  Count.measurable_block G u s B (Spot.ends G j)

theorem tail_mono (hs : 0 < s) (hB : B' ≤ B) (j : Spot.Site V E) (x : Snapshot N V E) :
    Spot.tail G u s B j x ≤ Spot.tail G u s B' j x := by
  let S := Spot.ends G j
  let k := fun i => G.amp x.1 true i * G.T x.1 s x.2 true i
  let c := fun i => G.T x.1 s x.2 true i / s
  have hk : 0 ≤ k := fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hc : 0 ≤ c := fun _ => div_nonneg (norm_nonneg _) hs.le
  have ht := Crossing.hasSum_tail G.u G.v hk hc u S
  refine hasSum_le (fun n => ?_) (ht B) (ht B')
  refine mul_le_mul_of_nonneg_left ?_ (Chain.law_nonneg _ _ hk (Crossing.step_nonneg hc) _ _)
  by_cases hh : B < Crossing.count S n
  · rw [ite_eq_left hh, ite_eq_left (hB.trans_lt hh)]
  rw [ite_eq_right hh]
  exact Crossing.trunc_nonneg _ _ _

theorem split (hd : Fill.Degree G) (hs : 0 < s) (B : ℝ)
    (j : Spot.Site V E) (x : Snapshot N V E) :
    Spot.tail G u s (B/4) j x ≤
      12 * ∑ i ∈ Spot.ends G j, Count.tail G u s (B/48) x i :=
  Crossing.split_le G.u G.v
    (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun _ => div_nonneg (norm_nonneg _) hs.le) u (Spot.ends_card hd j) B

variable {ν : Measure (Snapshot N V E)}

theorem integrable_relaxed (hd : Fill.Degree G) (hs : 0 < s)
    (hi : Integrable (fun x => ∑ i, Count.tail G u s (B/48) x i) ν)
    (j : Spot.Site V E) : Integrable (Spot.tail G u s (B/4) j) ν := by
  have hu : Integrable (fun x => ∑ i ∈ Spot.ends G j, Count.tail G u s (B/48) x i) ν :=
    integrable_finsetSum _ fun i _ => Count.integrable_tail G hs hi i
  refine (hu.const_mul 12).mono' (tail_measurable G u s (B/4) j).aestronglyMeasurable ?_
  exact ae_of_all _ fun x => (Real.norm_of_nonneg (tail_nonneg G u hs _ j x)).trans_le
    (split G u hd hs B j x)

theorem integrable_tail (hs : 0 < s) (hB : 0 ≤ B)
    {j : Spot.Site V E} (hi : Integrable (Spot.tail G u s (B/4) j) ν) :
    Integrable (Spot.tail G u s B j) ν := by
  refine hi.mono' (tail_measurable G u s B j).aestronglyMeasurable ?_
  exact ae_of_all _ fun x => (Real.norm_of_nonneg (tail_nonneg G u hs _ j x)).trans_le
    (tail_mono G u hs (show B/4 ≤ B by linarith only [hB]) j x)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Passage
end

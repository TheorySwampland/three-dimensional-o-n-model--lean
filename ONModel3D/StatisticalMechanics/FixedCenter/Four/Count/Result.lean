module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Count.Snapshot
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Count.Entropy
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Tilted.Snapshot

/-! Paying the shifted count tails at a single observation by the original unrefined pressure and entropy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Count

open Finset MeasureTheory
open Four.Stream
open Leaf (Side)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E]
  (G : Graph N V E) {B L K D s : ℝ} {t : E → ℝ}
  {ν : Measure (Snapshot N V E)} [IsProbabilityMeasure ν]

theorem bound_snapshot (t : E → ℝ) (hs : 0 < s) (hL : 0 < L)
    {x : Snapshot N V E} (hr : ∀ i, G.amp x.1 true i * G.T x.1 s x.2 true i ≤ K)
    (hK : K * Real.exp L ≤ L * B / 192) :
    (∑ i, tail G t s (B / 48) x i) ≤
      2 / L * (G.gain (fun e => 2 * t e) s x + loss E B L) := by
  have ha : 0 ≤ G.amp x.1 true := fun _ => norm_nonneg _
  have hT : 0 ≤ G.T x.1 s x.2 true := fun _ => norm_nonneg _
  rw [Graph.gain, ← Chain.gain_leaf _ _ ha _ hs hT]
  exact bound G.u G.v (fun i => mul_nonneg (ha i) (hT i))
    (fun i => div_nonneg (hT i) hs.le) t hL hr hK

theorem estimate (ht : ∀ e, |2 * t e| ≤ 1) (hs : 0 < s)
    (hb : Endpoint.cost 1 * s ≤ 1 / (16 * G.β))
    (hD : Shift.Entropy ν (G.snap s) D)
    (hL : 0 < L) (hr : ∀ᵐ x ∂ν, ∀ i, G.amp x.1 true i * G.T x.1 s x.2 true i ≤ K)
    (hK : K * Real.exp L ≤ L * B / 192) :
    Integrable (fun x => ∑ i, tail G t s (B / 48) x i) ν ∧
    (∫ x, ∑ i, tail G t s (B / 48) x i ∂ν) ≤
      2 / L * (Tilted.gain G (fun e => 2 * t e) + D +
        Fintype.card (Side E) * Real.exp (-(L * B / 192))) := by
  refine entropy hD (Tilted.moment G (t := fun e => 2 * t e) ht hs hb) hL ?_
    (fun x => sum_nonneg fun i _ => nonneg_tail G t hs (B / 48) x i)
    (hr.mono fun _ hx => bound_snapshot G t hs hL hx hK)
  exact Finset.measurable_fun_sum _ fun i _ => measurable_tail G t s (B / 48) i

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Count
end

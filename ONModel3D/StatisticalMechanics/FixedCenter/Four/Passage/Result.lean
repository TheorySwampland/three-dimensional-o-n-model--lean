module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Passage.Contribution
import Mathlib.Tactic

/-! Combining the annular comparison with the paid count tail gives the
fixed-snapshot estimate of response/passage-angle.md (3), (5), (7).
The constant is independent of volume, rotation angle and mesh size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Passage

open MeasureTheory Four.Stream Finset
open Leaf (Side)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph N V E) (u : E → ℝ)
    {ν : Measure (Snapshot N V E)} [IsProbabilityMeasure ν] {t b s A C D L : ℝ}
    (h : Spot.Compares G u s (1/(2*b)) C A ν) (hA : 1 ≤ A)
    (hd : Fill.Degree G) (ht : 0 < t) (ha : Word.floorSize t ≤ Spot.size C)
    (hC : 1 ≤ C) (hb : 0 < b) (hs : 0 < s)
    (hq : ∀ᵐ x ∂ν, Flow.Bounded (2*C) x.1)
    (hT : ∀ᵐ x ∂ν, ∀ i, G.T x.1 s x.2 true i ∈ Set.Icc (1/2:ℝ) 2)

include h hA hd ht ha hC hb hs hq hT

theorem bound (hi : Integrable (fun x => ∑ i, Count.tail G u s (1/(2*b)/48) x i) ν) :
    (∫ x, ∑ i, Retained.remainder G u t b s x i ∂ν) ≤ (2:ℝ)^30 * A *
      (C * (∫ x, ∑ i, Count.tail G u s (1/(2*b)/48) x i ∂ν) +
        Fintype.card (Side E) * C^2 * Word.floorSize t / b) := by
  have he (p : Bool) := integral_contribution G u h hA hd (floor_pos ht) ha hC hb hs hi p
  have hr : Integrable (fun x => ∑ i, Retained.remainder G u t b s x i) ν :=
    integrable_finsetSum univ fun i _ => Retained.integrable_remainder G u t b hs hq hT i
  have hf := integrable_finsetSum univ (fun p _ => (he p).1)
  refine (integral_mono_ae hr hf ?_).trans ?_
  · filter_upwards [hq] with x hx
    unfold contribution
    rw [sum_comm]
    exact sum_le_sum fun i _ => remainder_le G u ht ha hC hb hs hx i
  rw [integral_finsetSum _ (fun p _ => (he p).1), Fintype.sum_bool]
  exact (add_le_add (he true).2 (he false).2).trans_eq (by ring)

theorem estimate (hu : ∀ e, |2 * u e| ≤ 1) (hc : Endpoint.cost 1 * s ≤ 1 / (16 * G.β))
    (hD : Shift.Entropy ν (G.snap s) D) (hL : 0 < L)
    (hK : 4*C * Real.exp L ≤ L * (1/(2*b)) / 192) :
    (∫ x, ∑ i, Retained.remainder G u t b s x i ∂ν) ≤ (2:ℝ)^30 * A *
      (C * (2 / L * (Tilted.gain G (fun e => 2 * u e) + D +
          Fintype.card (Side E) * Real.exp (-(L * (1/(2*b)) / 192)))) +
        Fintype.card (Side E) * C^2 * Word.floorSize t / b) := by
  have h₁ := zero_lt_one.trans_le hA
  have h₂ := zero_lt_one.trans_le hC
  have hh : ∀ᵐ x ∂ν, ∀ i, G.amp x.1 true i * G.T x.1 s x.2 true i ≤ 4*C := by
    filter_upwards [hq,hT] with x hx hy i
    exact (mul_le_mul (hx.amp G true i) (hy i).2 (norm_nonneg _) (by positivity)).trans_eq
      (by ring)
  obtain ⟨hi,hf⟩ := Count.estimate G hu hs hc hD hL hh hK
  exact (bound G u h hA hd ht ha hC hb hs hq hT hi).trans
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hf h₂.le)
      le_rfl) (by positivity))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Passage
end

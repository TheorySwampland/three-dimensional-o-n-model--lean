module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Terminal

/-! Pointwise payment for a primary test and a shifted test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word

open MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side corner)
open Five.Change (Moment)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E]
  {G : Graph N V E} {s t C D K : ℝ}
  {ν : Measure (Snapshot N V E)} {p k : Bool} {b : Profile N V E → Side E → ℝ}
variable {x : Snapshot N V E}

theorem shifted_price (G : Graph N V E) (ht : Small t) (hs : 0 < s) (hK : 1 ≤ K)
    (x : Snapshot N V E) (p : Bool) (b : Profile N V E → Side E → ℝ) :
    paid G s t p true b x ≤ 36 * tolerance t * square G s t p true b x +
      12 * price t K * ∑ i, both G p (response G s t p true b x) i := by
  let f (i : Side E) := (divisor G p true t x i * b (View.record G s x) i) ^ 2
  let Q := response G s t p true b x
  have hQ (q) : 0 ≤ Q q := response_nonneg G hs ht p true b x q
  refine le_trans ?_ (expense_single ht K (f := f) (fun _ => sq_nonneg _) (both_nonneg G p Q))
  refine Finset.sum_le_sum fun i _ => ?_
  have hy : Q (shifted G p (!p) i) ≤ Q (shifted G p false i) + Q (shifted G p true i) := by
    cases (!p)
    · exact le_add_of_nonneg_right (hQ _)
    exact le_add_of_nonneg_left (hQ _)
  exact shifted_young ht hK (b (View.record G s x) i) (hQ _) (hQ _) hy

variable [DecidableEq V] [DecidableEq E]

theorem primary_price (hd : Fill.Degree G) (ht : Small t) (hs : 0 < s) (hK : 1 ≤ K)
    (hq : Flow.Bounded K x.1) (hT : ∀ i, G.T x.1 s x.2 true i ≤ 2)
    (p : Bool) (b : Profile N V E → Side E → ℝ) :
    paid G s t p false b x ≤ 36 * tolerance t * square G s t p false b x +
      12 * price t K * ∑ i, both G p (response G s t p false b x) i := by
  let f (i : Side E) := (divisor G p false t x i * b (View.record G s x) i) ^ 2
  let Q := response G s t p false b x
  have hQ (q) : 0 ≤ Q q := response_nonneg G hs ht p false b x q
  have ho := offer_nonneg ht b (View.record G s x)
  refine le_trans ?_ (expense_near hd p ht K (f := f) (fun _ => sq_nonneg _) (both_nonneg G p Q))
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := primary_ibp G p (View.nonneg G hs x) ho i
  dsimp only at hi
  rw [← Finset.sum_add_distrib] at hi
  refine (mul_le_mul_of_nonneg_left hi (ho i)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  exact pair_young ht (floor_divisor G p false ht x i) (floor_divisor G p false ht x j)
    (terminal_radius hK hq hT hj) (b (View.record G s x) i) (b (View.record G s x) j)
    (hQ (shifted G p false j)) (hQ (shifted G p true j))

theorem payment_point (hd : Fill.Degree G) (ht : Small t) (hs : 0 < s) (hK : 1 ≤ K)
    (hq : Flow.Bounded K x.1) (hT : ∀ i, G.T x.1 s x.2 true i ≤ 2)
    (p k : Bool) (b : Profile N V E → Side E → ℝ) :
    paid G s t p k b x ≤ 36 * tolerance t * square G s t p k b x +
      12 * price t K * (momentSum G s t p k b (shifted G p false) 2 x +
        momentSum G s t p k b (shifted G p true) 2 x) := by
  simp only [momentSum, ← Finset.sum_add_distrib]
  cases k
  · exact primary_price hd ht hs hK hq hT p b
  exact shifted_price G ht hs hK x p b

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end

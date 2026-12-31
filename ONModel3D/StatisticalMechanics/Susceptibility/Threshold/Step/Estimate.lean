module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Step.Reading

/-! Two components are summed only after applying the wall estimates to
each product. The common bound covers first differences of both magnetic
legs and mixed second differences of the first one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Step

open PhaseDiagram Direction Determinant
open Synchronous (Reading)
open Regular (delta PairBound TripleBound)
open Line (moveBy)

def wall (x : Site) (r : ℕ) := move x (box (r-1))

/-- All the difference words are conditioned on one fixed wall. -/
structure Prepared (β : ℝ) (T : Finset Site) (ν : Law) (p R r : ℕ) (K : ℝ)
    (x : Site) (X : Reading) (k : ℕ) : Prop where
  fits : ∀ I : List (Fin 3), I.length ≤ k → Fits T (wall x r) (moveBy x (difference I X))
  price : ∀ I : List (Fin 3), I.length ≤ k →
    moment ν (↑(4*p : ℕ)) (predict β (wall x r) (moveBy x (difference I X))) ≤ K / (R:ℝ)^I.length

def budget (C K : ℝ) := 2 * (C * (K * (K*K)))

variable {β C K a : ℝ} {T : Finset Site} {L : Test} {ν : Law} {p R r : ℕ}
    {x y z : Site} {Y : Reading}

private theorem combine {f : Fin 2 → ℝ} {b : ℝ} (h : ∀ k, |f k| ≤ b) :
    |∑ k, f k| ≤ 2*b :=
  (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun i _ => h i).trans_eq
    (by simp [two_mul]))

structure Magnetic (R : ℕ) (C : ℝ) (Q : Regular.TripleTable) (y x z : Site) : Prop where
  value : |Q y x z| ≤ C
  first : ∀ d, |delta d (fun u => Q y u z) x| ≤ C / R
  second : ∀ d, |delta d (Q y x) z| ≤ C / R

namespace Observer

variable (h : Observer β T L ν p C) (hk : 1 ≤ K)
    (hx : ∀ k, Prepared β T ν p R r K x (spin a k) 2)
    (hz : ∀ k, Prepared β T ν p R r K z (spin a k) 2)
    (hs : Disjoint (neighborhood (wall x r)) (neighborhood (wall z r)))
    (hy : Prepared β T ν p R r K y Y 0)
    (ht : Disjoint (neighborhood (wall y r)) (neighborhood (wall x r)))
    (hu : Disjoint (neighborhood (wall y r)) (neighborhood (wall z r)))

include h hk hx hz hs

theorem pair_order (I J : List (Fin 3)) (hi : I.length ≤ 2) (hj : J.length ≤ 2) :
    |Step.pair L a I J x z| ≤ budget C K / (R:ℝ)^(I.length + J.length) := by
  have hK := zero_le_one.trans hk
  rw [budget, mul_div_assoc]
  refine combine fun k => ?_
  refine (h.pair_le ((hx k).fits I hi) ((hz k).fits J hj) hs).trans ?_
  rw [mul_div_assoc, pow_add]
  refine mul_le_mul_of_nonneg_left ?_ h.nonneg
  refine (mul_le_mul ((hx k).price I hi) ((hz k).price J hj)
    ENNReal.toReal_nonneg (by positivity)).trans ?_
  rw [div_mul_div_comm]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity) hk) (by positivity)

theorem pair_bound : PairBound R (budget C K) (Step.pair L a [] []) x z := by
  have hh := h.pair_order hk hx hz hs
  constructor
  · simpa using hh [] [] (by simp) (by simp)
  · intro d
    rw [pair_left]
    simpa using hh [d] [] (by simp) (by simp)
  · intro d
    rw [pair_right]
    simpa using hh [] [d] (by simp) (by simp)
  · intro d e
    change |delta d (fun t => delta e (fun u => Step.pair L a [] [] u z) t) x| ≤ _
    simp_rw [pair_left]
    simpa using hh [d,e] [] (by simp) (by simp)

include hy ht hu

theorem triple_order (G I J : List (Fin 3)) (hg : G.length ≤ 0)
    (hi : I.length ≤ 2) (hj : J.length ≤ 2) :
    |Step.triple L Y a G I J y x z| ≤ budget C K / (R:ℝ)^(G.length + (I.length + J.length)) := by
  have hK := zero_le_one.trans hk
  rw [budget,mul_div_assoc]
  refine combine fun k => ?_
  refine (h.triple_le (hy.fits G hg) ((hx k).fits I hi) ((hz k).fits J hj) hs ht hu).trans ?_
  rw [mul_div_assoc,pow_add,pow_add]
  refine mul_le_mul_of_nonneg_left ?_ h.nonneg
  have hm := mul_le_mul ((hx k).price I hi) ((hz k).price J hj)
    ENNReal.toReal_nonneg (by positivity)
  refine (mul_le_mul (hy.price G hg) hm
    (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (by positivity)).trans_eq ?_
  rw [div_mul_div_comm,div_mul_div_comm]

theorem magnetic : Magnetic R (budget C K) (Step.triple L Y a [] [] []) y x z := by
  have hh := h.triple_order hk hx hz hs hy ht hu
  constructor
  · simpa using hh [] [] [] (by simp) (by simp) (by simp)
  · intro d
    rw [triple_left]
    simpa using hh [] [d] [] (by simp) (by simp) (by simp)
  · intro d
    rw [triple_right]
    simpa using hh [] [] [d] (by simp) (by simp) (by simp)

end Observer

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Step
end

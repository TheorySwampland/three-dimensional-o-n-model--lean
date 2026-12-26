module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Difference.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Absorb all deviations above the reciprocal time cutoff into half
of the pointwise central dissipation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Difference

open Four.Stream
open Leaf (Side)

private theorem deviation_arith {x y u v r t : ℝ} (hv : 0 ≤ v) (hu : v ≤ u)
    (hr : 1/2 ≤ r) (ht : 4*(|x|+|y|) ≤ t/16384) :
    |(x*u-y*v)/r^2| ≤ u*t/16384 := by
  have hu' := hv.trans hu
  have hr' : 0 < r := by linarith
  have ht' : 0 ≤ t := by linarith only [ht,abs_nonneg x,abs_nonneg y]
  rw [abs_div, abs_of_nonneg (sq_nonneg r), div_le_iff₀ (sq_pos_of_pos hr')]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hv, abs_of_nonneg hu']
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu (abs_nonneg _))).trans ?_
  have hr'' : 1/4 ≤ r^2 := by nlinarith only [hr]
  linarith only [mul_le_mul_of_nonneg_right ht hu',
    mul_le_mul_of_nonneg_left hr'' (mul_nonneg hu' ht')]

namespace Window

variable {b K R s : ℝ} (w : Window b K R) {N : ℕ+} {V E : Type}
  [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : Graph N V E)
  (a : E → ℝ) {ω : Snapshot N V E}

include w

theorem deviation_bound (hs : s ∈ Ito.slab b) (hq : Flow.Bounded K ω.1)
    (hx : ∀ j, |ω.2 j| ≤ R) (i : Side E) :
    |Flow.deviation G a ω.1 s ω.2 i| ≤ U G a s ω i * b⁻¹/16384 := by
  have ht := w.box G hs hq hx
  have hp := w.pos hs
  obtain ⟨hv,hu⟩ := slope_order G a hp (w.product hs) hq ht i
  rw [deviation_eq]
  exact deviation_arith hv hu (ht i).1 ((mul_le_mul_of_nonneg_left (add_le_add
    (signal_true_bound G hp w.hK hq ht i)
    (signal_false_bound G hp hq hx ht i)) (by norm_num)).trans (w.scaled hs))

theorem deviation_le (hs : s ∈ Ito.slab b) (hq : Flow.Bounded K ω.1)
    (hx : ∀ j, |ω.2 j| ≤ R) (i : Side E) :
    Flow.deviation G a ω.1 s ω.2 i ≤ short G a b s ω i + cost G a b s ω i / 16384 := by
  rw [short, cost]
  split
  · next h =>
      rw [min_eq_left h, ← sq]
      exact le_add_of_nonneg_right (by positivity)
  next h =>
    rw [zero_add, min_eq_right (le_of_not_ge h)]
    exact (le_abs_self _).trans (w.deviation_bound G a hs hq hx i)

theorem rate_le (hs : s ∈ Ito.slab b) (hq : Flow.Bounded K ω.1)
    (hx : ∀ j, |ω.2 j| ≤ R) :
    Flow.rate G a ω.1 s ω.2 + (∑ i, cost G a b s ω i)/16384 ≤
      (∑ i, short G a b s ω i) +
      3 * (Fintype.card (Side E) : ℝ) * Real.exp (-(1 / (2*√b))) := by
  have h (i : Side E) :
      -Flow.loss G a ω.1 s ω.2 i + Flow.deviation G a ω.1 s ω.2 i +
        cost G a b s ω i / 16384 ≤
      short G a b s ω i + 3 * Real.exp (-(1 / (2*√b))) := by
    linarith only [w.deviation_le G a hs hq hx i, w.loss_ge G a hs hq hx i]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_div,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  exact hsum.trans_eq (by ring)

end Window

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Difference
end

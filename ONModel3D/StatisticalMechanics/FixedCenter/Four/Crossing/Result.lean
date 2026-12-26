module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Crossing.Split
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Crossing.Swap

/-! First-moment tails for the terminal count after a radial lift.
The two alternatives are summed against independent terminal samples.
The comparison is uniform over the size and location of the patch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Crossing

open MeasureTheory Finset PhaseDiagram
open Leaf (Side)
open Five.Angular (Flow)
open scoped Classical

variable {V E : Type} {S : Finset (Side E)} {B z : ℝ}
  {k c k' c' : Side E → ℝ}

theorem pair_le {p q r s x y : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : y ≤ x/4 → p*s ≤ r*q) (B : ℝ) :
    p * (if B < x then x else 0) * s ≤
      4 * (p * (s * (if B/4 < y then y else 0))) + r * (q * (if B/4 < x then x else 0)) := by
  have ha : 0 ≤ 4 * (p * (s * (if B/4 < y then y else 0))) := by split <;> positivity
  have hb : 0 ≤ r * (q * (if B/4 < x then x else 0)) := by split <;> positivity
  by_cases hB : B < x
  · rw [ite_eq_left hB]
    rcases le_or_gt y (x/4) with h₁ | h₁
    · refine le_add_of_nonneg_of_le ha ?_
      rw [ite_eq_left (show B/4 < x by linarith only [hB, hx]), ← mul_assoc r, mul_right_comm p]
      exact mul_le_mul_of_nonneg_right (h h₁) hx
    · refine le_add_of_le_of_nonneg ?_ hb
      rw [ite_eq_left (show B/4 < y by linarith only [hB, h₁])]
      calc
        _ ≤ p * (4 * y) * s := by gcongr; linarith only [h₁]
        _ = _ := by ring
  rw [ite_eq_right hB, mul_zero, zero_mul]
  exact add_nonneg ha hb

variable [Fintype V] [Fintype E] (u v : E → V)

theorem compare (h : Stretch S z k c k' c') (t : E → ℝ) (B : ℝ) :
    tail u v k c t S B ≤ 8 * tail u v k' c' t S (B/4) := by
  let p := Chain.law u v k (step c) t
  let q := Chain.law u v k' (step c') t
  let f (x : ℝ) (n : Flow (Side E)) := if x < count S n then count S n else 0
  let L := tail u v k' c' t S (B/4)
  have hp : HasSum p 1 := Chain.hasSum_law _ _ h.hk (step_nonneg h.hc) _
  have hq : HasSum q 1 := Chain.hasSum_law _ _ h.hk' (step_nonneg h.hc') _
  have hL : HasSum (fun n => q n * f (B/4) n) L := hasSum_tail u v h.hk' h.hc' t S _
  have ha (n) : 0 ≤ p n := Chain.law_nonneg _ _ h.hk (step_nonneg h.hc) _ n
  have hb (n) : 0 ≤ q n := Chain.law_nonneg _ _ h.hk' (step_nonneg h.hc') _ n
  have hu (n) : p n * f B n ≤ 4 * (p n * L) + q n * f (B/4) n := by
    have he := hasSum_le (hf := hq.mul_left (p n * f B n))
      (hg := ((hL.mul_left (p n)).mul_left 4).add (hp.mul_right (q n * f (B/4) n)))
      (fun m => pair_le (ha n) (hb n) (ha m) (hb m) (count_nonneg S n)
        (count_nonneg S m) (fun hm => swap u v h t hm) B)
    simpa only [mul_one, one_mul] using he
  have he := hasSum_le hu (hasSum_tail u v h.hk h.hc t S B) (((hp.mul_right L).mul_left 4).add hL)
  have hl : 0 ≤ L := nonneg u v h.hk' h.hc' t S _
  change _ ≤ 8 * L
  linarith only [he, hl]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Crossing
end

module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Passage.Tail
import Mathlib.Tactic

/-! A response above the threshold is controlled by either incident
block of terminal totals. Each inverse radius is paired only with its
own block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Passage

open MeasureTheory Four.Stream Finset
open Leaf (Side)
open Rotation (U)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph N V E) (u : E → ℝ) {C s b B t : ℝ} {x : Snapshot N V E} {i : Side E}

theorem high_nonneg (hC : 1 ≤ C) (hs : 0 < s) (B : ℝ) (j : Spot.Site V E)
    (x : Snapshot N V E) : 0 ≤ high G u s B C j x := by
  have ht := tail_nonneg G u hs B j x
  have hr := radius_nonneg G hC j x
  unfold high
  positivity

theorem high_count (hb : 0 < b) (hs : 0 < s) (hu : b⁻¹ < U G u s x i) (p : Bool) :
    U G u s x i ≤ 2 * Spot.tail G u s (1/(2*b)) (Spot.atSide G p i) x := by
  have ha := Flow.amp_nonneg G x.1
  have ht : 0 ≤ G.T x.1 s x.2 true := fun _ => norm_nonneg _
  have he : U G u s x i ≤ Leaf.K G.u G.v (G.amp x.1 true) u s (G.T x.1 s x.2 true) i :=
    sub_le_self _ (Leaf.K_nonneg G.u G.v ha 0 hs ht i)
  have hc : 2*(1/(2*b)) = b⁻¹ := by field_simp
  exact he.trans (Crossing.high G.u G.v ha hs ht u (Spot.incident G i p)
    (show 0 ≤ 1/(2*b) by positivity) (hc.trans_le (hu.le.trans he)))

theorem high_side (hC : 1 ≤ C) (hb : 0 < b) (hs : 0 < s) (hu : b⁻¹ < U G u s x i)
    (p : Bool) :
    (1 + 2/radius G C (Spot.atSide G p i) x) * U G u s x i ≤
      high G u s (1/(2*b)) C (Spot.atSide G p i) x := by
  have hr := radius_nonneg G hC (Spot.atSide G p i) x
  refine (mul_le_mul_of_nonneg_left (high_count G u hb hs hu p)
    (show 0 ≤ 1 + 2/radius G C (Spot.atSide G p i) x by positivity)).trans_eq ?_
  unfold high
  ring

theorem factor_high (hC : 1 ≤ C) (hb : 0 < b) (hs : 0 < s) (hq : Flow.Bounded (2*C) x.1)
    (hu : b⁻¹ < U G u s x i) :
    Retained.factor G x i * U G u s x i ≤
      ∑ p, high G u s (1/(2*b)) C (Spot.atSide G p i) x := by
  have hp := Velocity.U_nonneg G u hs x i
  refine (mul_le_mul_of_nonneg_right (factor_le G hq i) hp).trans ?_
  rw [Fintype.sum_bool]
  linarith only [hp,high_side G u hC hb hs hu true,high_side G u hC hb hs hu false]

theorem floor_pos (ht : 0 < t) : 0 < Word.floorSize t := Real.rpow_pos_of_pos ht _

theorem remainder_le (ht : 0 < t) (ha : Word.floorSize t ≤ Spot.size C) (hC : 1 ≤ C)
    (hb : 0 < b) (hs : 0 < s) (hq : Flow.Bounded (2*C) x.1) (i : Side E) :
    Retained.remainder G u t b s x i ≤
      ∑ p, payment G u s b C (Word.floorSize t) (Spot.atSide G p i) x := by
  have h₁ := sum_nonneg (s := univ) fun p _ =>
    high_nonneg G u hC hs (1/(2*b)) (Spot.atSide G p i) x
  have h₂ := sum_nonneg (s := univ) fun p _ =>
    low_nonneg G hC (floor_pos ht) (Spot.atSide G p i) x
  simp only [payment,sum_add_distrib,← mul_sum,Retained.remainder]
  split
  · next hj =>
    by_cases hu : b⁻¹ < U G u s x i
    · exact (factor_high G u hC hb hs hq hu).trans
        (le_add_of_nonneg_right (mul_nonneg (inv_pos.mpr hb).le h₂))
    have hf := factor_low G hC hq (floor_pos ht) ha i
      (Or.resolve_left (show _ ∨ _ from hj) hu)
    rw [mul_comm]
    exact (mul_le_mul (not_lt.mp hu) hf (zero_le_one.trans (Retained.factor_one G x i))
      (inv_pos.mpr hb).le).trans (le_add_of_nonneg_left h₁)
  exact add_nonneg h₁ (mul_nonneg (inv_pos.mpr hb).le h₂)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Passage
end

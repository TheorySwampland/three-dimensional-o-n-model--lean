module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Simon.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Simon.Prefix

/-! Two ways of paying for the first stop, as in large-charge/foldcharge.md.
The prefix estimate pays at the entering bond. The double-mark estimate
pays at the destination and can also cover the initial site. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop

open NonGaussian Bridge Bridge.Sector

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]

namespace Simon

variable {g : Bridge.Graph I E} (t : I → ℝ) {b : I} (s η : I → ℝ) {C : ℝ} (H : Barrier g b C)

private def difference (a : I) (q : I → ℝ) : ℝ :=
  excess g t b s a q - H.visit η a q * vacuum g t

private theorem continuous_difference (a : I) : Continuous (difference t s η H a) :=
  (continuous_excess g t b s a).sub ((H.continuous_visit η a).mul continuous_const)

/-- On arrival, the part of the failed mass beyond s costs at most
the current reward. The visit barrier bounds all later rewards as well. -/
private theorem difference_step (h0 : 0 ≤ t) (h1 : t ≤ 1) (hb : t b = 0)
    (hs : 0 ≤ s) (hη : 0 ≤ η) (h : ∀ i, 1 - t i ≤ s i + η i)
    {q : I → ℝ} (hq : 0 ≤ q) (hQ : q ≤ 1) (a : I) :
    difference t s η H a q ≤
      t a * ∑ j, g.jump a j * ∫ y in (0 : ℝ)..q a, difference t s η H j (Function.update q a y) := by
  let cost := ∑ j, g.jump a j * ∫ y in (0 : ℝ)..q a, H.visit η j (Function.update q a y)
  have hc : 0 ≤ cost := by
    refine Finset.sum_nonneg fun j _ => mul_nonneg (g.jump_nonneg a j)
      (intervalIntegral.integral_nonneg (show 0 ≤ q a from hq a) fun y hy => ?_)
    exact H.visit_nonneg η hη j (update_nonneg hq a hy.1) ((update_le q a hy.2).trans hQ)
  have hv : η a * source g q a b + t a * cost ≤ H.visit η a q :=
    (add_le_add_right (mul_le_of_le_one_left hc (h1 a)) _).trans (H.visit_step η hη a hq hQ)
  have ha : (1 - s a) * source g q a b ≤ (t a + η a) * source g q a b :=
    mul_le_mul_of_nonneg_right (by linarith only [h a]) (source_nonneg g q a b)
  have hstep := prefix_step g t b s h0 h1 hb hs hq hQ a
  have hsplit : (∑ j, g.jump a j *
        ∫ y in (0 : ℝ)..q a, difference t s η H j (Function.update q a y)) =
      (∑ j, g.jump a j * ∫ y in (0 : ℝ)..q a, excess g t b s j (Function.update q a y)) -
        cost * vacuum g t := by
    dsimp only [cost]
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold difference
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_mul_const, mul_sub, mul_assoc]
    · exact ((continuous_excess g t b s j).comp (continuous_section q a)).intervalIntegrable _ _
    · exact (((H.continuous_visit η j).comp (continuous_section q a)).mul
        continuous_const).intervalIntegrable _ _
  rw [hsplit, difference, excess]
  linarith only [hstep, mul_le_mul_of_nonneg_right ha (vacuum_pos g t).le,
    mul_le_mul_of_nonneg_right hv (vacuum_pos g t).le]

private theorem difference_nonpos (h0 : 0 ≤ t) (h1 : t ≤ 1) (hb : t b = 0)
    (hs : 0 ≤ s) (hη : 0 ≤ η) (h : ∀ i, 1 - t i ≤ s i + η i) (a : I) :
    difference t s η H a 1 ≤ 0 := by
  refine subsolution_nonpos g (continuous_difference t s η H) zero_le_one ?_ a
  intro q hq hQ i
  rcases le_or_gt (difference t s η H i q) 0 with he | he
  · exact Or.inl he
  have hstep := difference_step t s η H h0 h1 hb hs hη h hq hQ i
  exact Or.inr (hstep.trans (mul_le_of_le_one_left
    (pos_of_mul_pos_right (he.trans_le hstep) (h0 i)).le (h1 i)))

end Simon

/-- Partial-radius Simon inequality with a prescribed split between
the cost on entering bonds and the cost of visits at marked sites. -/
theorem simon (g : Bridge.Graph I E) (t : I → ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (a b : I) (hb : t b = 0) (s η : I → ℝ) (hs : 0 ≤ s) (hη : 0 ≤ η)
    (h : ∀ i, 1 - t i ≤ s i + η i) {C : ℝ} (H : Barrier g b C) :
    response g 1 a b ≤ s a * response g 1 a b +
      (∑ u, ∑ v, g.jump u v * response g t a u * s v * response g 1 v b) +
      C * ∑ x, η x * pairResponse g 1 a b x := by
  have he := Simon.difference_nonpos t s η H h0 h1 hb hs hη h a
  rw [Simon.difference, Simon.excess, mul_one, Simon.endpoint_price, source_eq] at he
  refine le_of_mul_le_mul_left ?_ (mul_pos (vacuum_pos g 1) (vacuum_pos g t))
  linarith only [he, mul_le_mul_of_nonneg_right (H.visit_top η hη a) (vacuum_pos g t).le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop
end

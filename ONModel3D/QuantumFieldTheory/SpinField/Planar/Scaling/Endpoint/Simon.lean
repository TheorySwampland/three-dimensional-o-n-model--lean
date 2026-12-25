module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Extraction
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Deletion.Ratio

/-!
# Simon's inequality for partial radii

This is the first-failure argument of sector/fold.md (6)–(7), applied
to the bridge recursion before summing the spatial words. A surviving
visit rescales its holding time. At the first failed visit the remaining
two-point function is bounded by its value on the full graph.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint

open NonGaussian Bridge Bridge.Sector

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Bridge.Graph I E)
  (t : I → ℝ) (b : I)

namespace Simon

/-- Cost after a jump whose destination fails the survival test. -/
private def loss (j : I) : ℝ := (1 - t j) * response g 1 j b

private def price (a : I) : ℝ := ∑ j, g.jump a j * loss g t b j

/-- The two prefixes are compared with their initial vacua cleared. -/
private def difference (a : I) (q : I → ℝ) : ℝ :=
  t a * source g q a b * vacuum g t -
    endpoint g (t * q) (price g t b) a * vacuum g 1

private theorem continuous_difference (a : I) : Continuous (difference g t b a) :=
  ((continuous_const.mul (continuous_source g a b)).mul continuous_const).sub
    (((continuous_endpoint g _ a).comp (continuous_const.mul continuous_id)).mul continuous_const)

omit [Fintype I] in
private theorem hold_scale (q : I → ℝ) (a : I) (f : (I → ℝ) → ℝ) :
    (∫ x in (0 : ℝ)..(t * q) a, f (Function.update (t * q) a x)) =
      t a * ∫ x in (0 : ℝ)..q a, f (t * Function.update q a x) := by
  simpa only [Pi.mul_apply, mul_zero, smul_eq_mul, Function.update_mul,
    Function.update_eq_self] using
    (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := q a)
      (fun x => f (Function.update (t * q) a x)) (t a)).symm

/-- The endpoint cost splits into the failed jump and its continuation
on the attenuated graph. The same holding variable is used in both terms. -/
private theorem price_step (h0 : 0 ≤ t) {q : I → ℝ} (hq : 0 ≤ q) (a : I) :
    endpoint g (t * q) (price g t b) a =
      t a * ∑ j, g.jump a j *
        ((∫ x in (0 : ℝ)..q a, vacuum g (t * Function.update q a x)) * loss g t b j +
          ∫ x in (0 : ℝ)..q a, endpoint g (t * Function.update q a x) (price g t b) j) := by
  rw [endpoint_step g (t * q) (fun i => mul_nonneg (h0 i) (hq i)),
    intervalIntegral.integral_mul_const, hold_scale t q a (vacuum g)]
  simp only [mul_add, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [price, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hold_scale t q a (fun r => endpoint g r (price g t b) j), mul_left_comm]

/-- The vacuum comparison charges a failed continuation to the full
two-point function, without a division by any residual response. -/
private theorem continuation_le (h0 : 0 ≤ t) (h1 : t ≤ 1)
    {q : I → ℝ} (hq : 0 ≤ q) (hQ : q ≤ 1) (a j : I) :
    (∫ x in (0 : ℝ)..q a, source g (Function.update q a x) j b) * vacuum g t ≤
      (∫ x in (0 : ℝ)..q a, vacuum g (t * Function.update q a x)) * vacuum g 1 *
        response g 1 j b := by
  have hu := continuous_section q a
  rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_mono_on (show 0 ≤ q a from hq a)
    ((((continuous_source g j b).comp hu).mul continuous_const).intervalIntegrable _ _)
    (((((continuous_vacuum g).comp (continuous_const.mul hu)).mul continuous_const).mul
      continuous_const).intervalIntegrable _ _) ?_
  intro x hx
  have hr := (update_le q a hx.2).trans hQ
  rw [source_eq, mul_right_comm]
  exact mul_le_mul (Prediction.vacuum_cross g h0 h1 (update_nonneg hq a hx.1) hr)
    (response_mono g hr j b) (response_nonneg g _ _ _)
    (mul_nonneg (vacuum_pos g _).le (vacuum_pos g _).le)

/-- After splitting off the price of the first failed jump, only the
difference at the next vertex remains. -/
private theorem difference_step (h0 : 0 ≤ t) (h1 : t ≤ 1) (hb : t b = 0)
    {q : I → ℝ} (hq : 0 ≤ q) (hQ : q ≤ 1) (a : I) :
    difference g t b a q ≤
      t a * ∑ j, g.jump a j * ∫ x in (0 : ℝ)..q a, difference g t b j (Function.update q a x) := by
  have hs : t a * source g q a b =
      t a * ∑ j, g.jump a j * ∫ x in (0 : ℝ)..q a, source g (Function.update q a x) j b := by
    rw [source_step g q hq]
    by_cases he : a = b
    · rw [he, hb, zero_mul, zero_mul]
    · rw [ite_eq_right he, zero_add]
  rw [difference, hs, price_step g t b h0 hq, mul_assoc (t a), mul_assoc (t a),
    ← mul_sub, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (h0 a)
  rw [mul_assoc (g.jump a j), mul_assoc (g.jump a j), ← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (g.jump_nonneg a j)
  have hu := continuous_section q a
  have hi := (continuous_source g j b).comp hu
  have hj := (continuous_endpoint g (price g t b) j).comp ((continuous_const (y := t)).mul hu)
  unfold difference loss
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  · linarith only [mul_le_mul_of_nonneg_right (continuation_le g t b h0 h1 hq hQ a j)
      (sub_nonneg.mpr (show t j ≤ 1 from h1 j))]
  · exact ((continuous_const.mul hi).mul continuous_const).intervalIntegrable _ _
  · exact (hj.mul continuous_const).intervalIntegrable _ _

private theorem difference_nonpos (h0 : 0 ≤ t) (h1 : t ≤ 1) (hb : t b = 0) (a : I) :
    difference g t b a 1 ≤ 0 := by
  refine subsolution_nonpos g (continuous_difference g t b) zero_le_one ?_ a
  intro q hq hQ i
  rcases le_or_gt (difference g t b i q) 0 with h | h
  · exact Or.inl h
  have hs := difference_step g t b h0 h1 hb hq hQ i
  exact Or.inr (hs.trans (mul_le_of_le_one_left
    (pos_of_mul_pos_right (h.trans_le hs) (h0 i)).le (h1 i)))

end Simon

/-- The finite-graph Simon inequality with partial squared radii.
Every visit has its own survival test, including visits at the endpoints. -/
theorem simon (g : Bridge.Graph I E) (t : I → ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (a b : I) (hb : t b = 0) :
    response g 1 a b ≤ (1 - t a) * response g 1 a b +
      ∑ u, ∑ v, g.jump u v * response g t a u * (1 - t v) * response g 1 v b := by
  have he : endpoint g t (Simon.price g t b) a = vacuum g t *
      ∑ u, ∑ v, g.jump u v * response g t a u * (1 - t v) * response g 1 v b := by
    rw [endpoint, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [source_eq, Simon.price, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [Simon.loss]; ring
  have h := Simon.difference_nonpos g t b h0 h1 hb a
  rw [Simon.difference, sub_nonpos, mul_one, he, source_eq] at h
  rw [← sub_le_iff_le_add']
  refine le_of_mul_le_mul_left ?_ (mul_pos (vacuum_pos g 1) (vacuum_pos g t))
  exact le_trans (le_of_eq (by ring)) (h.trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint
end

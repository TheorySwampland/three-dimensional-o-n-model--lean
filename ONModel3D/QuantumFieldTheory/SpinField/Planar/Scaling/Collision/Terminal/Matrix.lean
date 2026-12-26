module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal.Matrix.Endpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Consequences of positivity for the two-state transfer,
xy-cft/endpoint/pair.md (4), (6) and xy-cft/kelvin/exclusion.md (5).
An error tending to zero in a finite Euler reading disappears before
either long-time projection. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal.Matrix

open Filter
open scoped Topology

variable {x y s a Lp Lb : ℝ}

/-- A vanishing error in a finite transfer still gives a nonnegative
reading at fixed total dose. -/
theorem flow_nonneg (hx : 0 ≤ x) (hy : 0 ≤ y) {T : ℝ} {v : ℝ × ℝ} {err : ℕ → ℝ}
    (he : Tendsto err atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, -err n ≤
      Lp * (euler x y T v n).1 + Lb * (euler x y T v n).2) :
    0 ≤ Lp * (flow x y T v).1 + Lb * (flow x y T v).2 := by
  have ht := tendsto_euler hx hy T v
  have hu := (ht.fst_nhds.const_mul Lp).add (ht.snd_nhds.const_mul Lb)
  simpa only [neg_zero] using le_of_tendsto_of_tendsto he.neg hu h

private theorem project {w : ℝ → ℝ} {F : ℝ → ℝ × ℝ} {v : ℝ × ℝ}
    (ht : Tendsto (fun t => w t • F t) atTop (𝓝 v)) (hw : ∀ t, 0 ≤ w t)
    (h : ∀ t, 0 ≤ Lp * (F t).1 + Lb * (F t).2) :
    0 ≤ Lp * v.1 + Lb * v.2 := by
  refine ge_of_tendsto ((ht.fst_nhds.const_mul Lp).add (ht.snd_nhds.const_mul Lb))
    (Eventually.of_forall fun t => ?_)
  rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, mul_left_comm Lp,
    mul_left_comm Lb, ← mul_add]
  exact mul_nonneg (hw t) (h t)

/-- The nilpotent case is affine in the dose. Seeing both signs forces
its slope to vanish. -/
theorem linear (h : ∀ T : ℝ, 0 ≤ Lp * (flow 2 0 T (a,1)).1 + Lb * (flow 2 0 T (a,1)).2) :
    Lp = 0 ∧ 0 ≤ Lb := by
  have hl (t : ℝ) : 0 ≤ Lp * (a + 2*t) + Lb := by
    have ht := h t
    rw [flow_zero (mul_zero _)] at ht
    simpa only [step, mul_zero, zero_mul, mul_one, add_zero, mul_comm t] using ht
  have hz : Lp = 0 := by
    by_contra hn
    have ht := hl (((-Lb - 1) / Lp - a) / 2)
    rw [show a + 2 * (((-Lb - 1) / Lp - a) / 2) = (-Lb - 1) / Lp by ring,
      mul_div_cancel₀ _ hn] at ht
    linarith only [ht]
  exact ⟨hz, by simpa only [hz, zero_mul, zero_add] using hl 0⟩

/-- Either sign of the first component is allowed, as is any convex
combination of the two input vectors. -/
theorem bound_of_sign (hs : 0 ≤ s) (h1 : s < 1) (ha : |a| ≤ 1)
    (h : ∀ T : ℝ, 0 ≤ Lp * (flow 2 (2*s^2) T (a,1)).1 + Lb * (flow 2 (2*s^2) T (a,1)).2) :
    |Lp| ≤ s * Lb := by
  rcases hs.eq_or_lt with h0 | h0
  · subst s
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero] at h
    rw [(linear h).1, abs_zero, zero_mul]
  · have hp := plusCoeff_pos h0 h1 (abs_le.mp ha).1
    have hn := minusCoeff_pos h0 h1 (abs_le.mp ha).2
    have hl := project (normalize hp.ne' (left_forward h0 a))
      (fun t => (div_pos (Real.exp_pos _) hp).le) h
    have hr := project (normalize hn.ne' (left_backward h0 a))
      (fun t => (div_pos (Real.exp_pos _) hn).le) (fun t => h (-t))
    exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hr]⟩

theorem bound (hs : 0 ≤ s) (h1 : s < 1)
    (h : ∀ T : ℝ, 0 ≤ Lp * (flow 2 (2*s^2) T (1,1)).1 + Lb * (flow 2 (2*s^2) T (1,1)).2) :
    |Lp| ≤ s * Lb :=
  bound_of_sign hs h1 (le_of_eq abs_one) h

/-- The single-end bound directly from finite transfers with errors
that go to zero at each fixed dose. -/
theorem bound_of_euler (hs : 0 ≤ s) (h1 : s < 1)
    (h : ∀ T : ℝ, ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      -err n ≤ Lp * (euler 2 (2*s^2) T (1,1) n).1 + Lb * (euler 2 (2*s^2) T (1,1) n).2) :
    |Lp| ≤ s * Lb := by
  apply bound hs h1
  intro T
  obtain ⟨_, he, ht⟩ := h T
  exact flow_nonneg zero_le_two (mul_nonneg zero_le_two (sq_nonneg s)) he ht

/-- A continuous reading homogeneous in the two endpoint vectors stays
nonnegative after the complementary projections. -/
theorem paired_nonneg (hs : 0 < s) (h1 : s < 1)
    (F : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (hc : Continuous (Function.uncurry F))
    (hm : ∀ (c d : ℝ) (v w : ℝ × ℝ), F (c • v) (d • w) = c * d * F v w)
    (h : ∀ T : ℝ, 0 ≤ F (flow 2 (2*s^2) T (1,1)) (flow (2*s^2) 2 (-T) (1,(s^2)⁻¹))) :
    0 ≤ F (1,s) (-1,s⁻¹) := by
  refine ge_of_tendsto ((hc.tendsto _).comp (paired hs h1)) (Eventually.of_forall fun T => ?_)
  simp only [Function.comp_apply, Function.uncurry_apply_pair, hm]
  exact mul_nonneg (mul_nonneg
    (div_pos (Real.exp_pos _) (plusCoeff_pos hs h1 (by norm_num : (-1 : ℝ) ≤ 1))).le
    (div_pos (Real.exp_pos _) (minusCoeff_pos hs h1 le_rfl)).le) (h T)

/-- Two finite transfers suffice, with no uniformity in the dose needed
for the error term. -/
theorem paired_of_euler (hs : 0 < s) (h1 : s < 1)
    (F : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (hc : Continuous (Function.uncurry F))
    (hm : ∀ (c d : ℝ) (v w : ℝ × ℝ), F (c • v) (d • w) = c * d * F v w)
    (h : ∀ T : ℝ, ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      -err n ≤ F (euler 2 (2*s^2) T (1,1) n) (euler (2*s^2) 2 (-T) (1,(s^2)⁻¹) n)) :
    0 ≤ F (1,s) (-1,s⁻¹) := by
  apply paired_nonneg hs h1 F hc hm
  intro T
  obtain ⟨_, he, ht⟩ := h T
  have hr := mul_nonneg zero_le_two (sq_nonneg s)
  have hx := tendsto_euler zero_le_two hr T (1,1)
  have hy := tendsto_euler hr zero_le_two (-T) (1,(s^2)⁻¹)
  have hp := (hc.tendsto _).comp (hx.prodMk_nhds hy)
  simpa only [neg_zero, Function.uncurry_apply_pair] using le_of_tendsto_of_tendsto he.neg hp ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal.Matrix

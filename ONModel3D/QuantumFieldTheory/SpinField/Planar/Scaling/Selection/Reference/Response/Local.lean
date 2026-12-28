module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Tuning.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Boundary.Output
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local estimates for zero and first order tuning. The working
radius is fixed before the permissible size of the microscopic change. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Response

open Tuning Boundary

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {U : V → W} {D : V → V →L[ℝ] W}
  {J : V →L[ℝ] W} {r K s a C δ ρ : ℝ}

theorem residual (h : Regular U D r K) (hs : s ≤ r) (hj : ‖D 0 - J‖ ≤ a)
    {x y : V} (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ s) :
    ‖U x - J x - (U y - J y)‖ ≤ (K*s+a)*‖x-y‖ := by
  have he : U x - J x - (U y - J y) =
      remainder U D 0 x - remainder U D 0 y + (D 0 - J) (x-y) := by
    simp only [remainder, sub_apply, map_sub, zero_add]
    abel
  rw [he, add_mul]
  exact (norm_add_le _ _).trans
    (add_le_add (h.source (by simpa using h.radius) hs hy hx)
      (((D 0 - J).le_opNorm _).trans (mul_le_mul_of_nonneg_right hj (norm_nonneg _))))

theorem derivative (h : Regular U D r K) (hs : s ≤ r) (hj : ‖D 0 - J‖ ≤ a)
    {x : V} (hx : ‖x‖ ≤ s) : ‖D x - J‖ ≤ K*s+a := by
  have he := h.derivative (hx.trans (hs.trans (le_add_of_nonneg_right h.radius)))
    (Z := 0) (by simpa using add_nonneg h.radius h.radius)
  rw [sub_zero] at he
  exact (norm_sub_le_norm_sub_add_norm_sub (D x) (D 0) J).trans
    (add_le_add (he.trans (mul_le_mul_of_nonneg_left hx h.nonneg)) hj)

/-- `s` is the radius in weighted coordinates, `δ` the residual
Lipschitz bound and `a` the permissible microscopic change. -/
structure Margin (C K r ρ s δ a : ℝ) : Prop where
  radius : 0 < s
  domain : s ≤ r
  nonneg : 0 ≤ δ
  inverse : budget C * δ ≤ 1/2
  perturb : 0 < a
  start : budget C * a ≤ s/2
  input : K*s+a ≤ δ
  layer : K*s ≤ ‖ρ‖ * δ

theorem margin (C : ℝ) (hk : 0 ≤ K) (hr : 0 < r) (hρ : ρ ≠ 0) :
    ∃ s δ a, Margin C K r ρ s δ a := by
  have small (M R : ℝ) (hR : 0 < R) : ∃ t > 0, (|M|+1)*t < R := by
    refine ⟨R / (2*(|M|+1)), by positivity, ?_⟩
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg hR.le (abs_nonneg M)]
  obtain ⟨δ, hd, hm⟩ := small (budget C) (1/2) (by norm_num)
  obtain ⟨s, hs, hp⟩ := small K (min r (min δ (‖ρ‖*δ))) (by positivity)
  obtain ⟨hd', hl⟩ := lt_min_iff.mp (lt_min_iff.mp hp).2
  rw [abs_of_nonneg hk] at hd' hl
  obtain ⟨a, ha, hq⟩ := small (budget C) (s/2) (by positivity)
  have hb := le_abs_self (budget C)
  have hm' := mul_le_mul_of_nonneg_right hb hd.le
  have hu := mul_le_mul_of_nonneg_right hb ha.le
  refine ⟨s, δ, a, hs, ?_, hd.le, by linarith, ha, by linarith, ?_, by linarith⟩
  · linarith [(lt_min_iff.mp hp).1, mul_nonneg (abs_nonneg K) hs.le]
  · linarith [mul_nonneg (abs_nonneg (budget C)) ha.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Response

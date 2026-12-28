module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Price
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Numerical comparison of the two response coefficients with the
branch probabilities. The thresholds are chosen before the level,
the active center, and the realized history. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale

open Filter

variable {ν : State} {α C N h x A K B c δ e : ℝ} {r : ℕ}

structure ResponseThreshold (α h A K N : ℝ) : Prop where
  trial : 256 * A ≤ N^(sigma α h / 4)
  wall : 200 * K ≤ N^(epsilon α * h / 4)

theorem eventually_threshold (ha : 0 < α) (hh : 0 < h) (A K : ℝ) :
    ∀ᶠ N : ℝ in atTop, ResponseThreshold α h A K N := by
  have hs := sigma_pos ha hh
  have he := epsilon_pos ha
  filter_upwards [(tendsto_rpow_atTop (by positivity : 0 < sigma α h / 4)).eventually_ge_atTop
    (256*A), (tendsto_rpow_atTop (by positivity : 0 < epsilon α * h / 4)).eventually_ge_atTop
    (200*K)] with N h₁ h₂
  exact ⟨h₁,h₂⟩

namespace Level

variable (t : Level ν α C N h r x)
include t

theorem half : keep α h (Q ν r N) (D ν r N) N x ≤ 1/2 := by
  refine (t.profile.keep_bound t.large.le t.start t.finish).2.trans ?_
  rw [Real.rpow_neg t.pos.le,one_div]
  exact (inv_le_inv₀ (Real.rpow_pos_of_pos t.pos _) two_pos).mpr
    (t.two.trans (Real.rpow_le_rpow_of_exponent_le t.large.le
      (by linarith only [t.narrow,t.reserve])))

/-- The variation error can be charged against the parent probability,
including the saving reserved for the square-root estimate. -/
theorem variation :
    N^(-(margin α / 8)) ≤ keep α h (Q ν r N) (D ν r N) N x * N^(-(epsilon α*h)/2) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (t.profile.keep_bound t.large.le t.start t.finish).1 (Real.rpow_nonneg t.pos.le _))
  rw [← Real.rpow_add t.pos]
  apply Real.rpow_le_rpow_of_exponent_le t.large.le
  have he := t.fine
  have hs := t.narrow
  rw [sigma_eq] at hs
  unfold margin
  unfold epsilon at he hs ⊢
  linarith only [he,hs,t.width]

theorem promote (hu : ResponseThreshold α h A K N)
    (hb : (B/c)^2 ≤ A * N^(-sigma α h / 4))
    (hl : δ ≤ K * keep α h (Q ν r N) (D ν r N) N x * N^(-(epsilon α*h)/4))
    (he : e^2 ≤ K * keep α h (Q ν r N) (D ν r N) N x * N^(-(epsilon α*h)/4)) :
    128 * (B/c)^2 ≤ 1 - keep α h (Q ν r N) (D ν r N) N x ∧
    100 * δ + 128 * (B/c)^2 * e^2 ≤ keep α h (Q ν r N) (D ν r N) N x := by
  let p := keep α h (Q ν r N) (D ν r N) N x
  have hp := keep_pos t.pos α h (Q ν r N) (D ν r N) x
  have hs : 0 < N^(sigma α h/4) := Real.rpow_pos_of_pos t.pos _
  have ht : 0 < N^(epsilon α*h/4) := Real.rpow_pos_of_pos t.pos _
  have h₁ : 128 * (B/c)^2 ≤ 1/2 := by
    rw [neg_div,Real.rpow_neg t.pos.le,← div_eq_mul_inv] at hb
    exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 128)).trans
      (by rw [← mul_div_assoc,div_le_iff₀ hs]; linarith only [hu.trial])
  have h₂ : K * p * N^(-(epsilon α*h)/4) ≤ p/200 := by
    rw [neg_div,Real.rpow_neg t.pos.le,← div_eq_mul_inv,div_le_iff₀ ht]
    linarith only [mul_le_mul_of_nonneg_right hu.wall (show 0 ≤ p from hp.le)]
  refine ⟨by linarith only [h₁,t.half],?_⟩
  have h₃ := mul_le_mul h₁ (he.trans h₂) (sq_nonneg e) (by norm_num)
  change 100 * δ + _ ≤ p
  linarith only [h₃,hl.trans h₂,show 0 < p from hp]

/-- A posterior variation and a full-window error pay both coefficients.
The same threshold works if either of the estimates is sharp. -/
theorem restore {E F V W : ℝ} (hF : 0 ≤ F) (hW : 0 ≤ W)
    (hu : ResponseThreshold α h A (2*(W+F)) N)
    (hb : (B/c)^2 ≤ A * N^(-sigma α h / 4))
    (hv : V ≤ W * N^(-(margin α / 8)))
    (hf : E ≤ F * keep α h (Q ν r N) (D ν r N) N x * N^(-(epsilon α*h)/2))
    (hl : δ ≤ 2 * (V+E)) (he : e^2 ≤ 2 * (V+E)) :
    128 * (B/c)^2 ≤ 1 - keep α h (Q ν r N) (D ν r N) N x ∧
    100 * δ + 128 * (B/c)^2 * e^2 ≤ keep α h (Q ν r N) (D ν r N) N x := by
  let p := keep α h (Q ν r N) (D ν r N) N x
  have hp : 0 < p := keep_pos t.pos ..
  have h₁ := hv.trans (mul_le_mul_of_nonneg_left t.variation hW)
  have h₂ : 2 * (V+E) ≤ 2*(W+F) * p * N^(-(epsilon α*h)/4) := by
    have hs : 0 < epsilon α * h := mul_pos (epsilon_pos t.growth.pos) t.width
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le t.large.le
        (show -(epsilon α*h)/2 ≤ -(epsilon α*h)/4 by linarith only [hs]))
      (by positivity : 0 ≤ 2*(W+F)*p))
    unfold p
    linarith only [h₁,hf]
  exact t.promote hu hb (hl.trans h₂) (he.trans h₂)

end Level

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale

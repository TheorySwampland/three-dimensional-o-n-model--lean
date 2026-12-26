module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Radial
import Mathlib.Tactic

/-! Quantitative direction comparison for the regularization in plateau/hit.md.
The small-field error is measured by the residual of the polynomial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit

open Filter Function MeasureTheory Set
open Far.Domination (link lookOn continuous_lookOn tendsto_mean tendsto_reading)
open scoped Topology BoundedContinuousFunction

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {B : Finset Site} {y : Site}
  {M : SpinConfiguration N → Fin N → ℝ} {G : SpinConfiguration N → Fin N → Fin N → ℝ}
  {δ c : ℝ} {i j : Fin N}

open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open Far (square square_nonneg)
open scoped ComplexConjugate

variable {X Y : SpinConfiguration N → ℂ} {a b : ℝ}

open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Tensor (corner point)

variable {l u : Fin 3 → ℝ} {ψ f : Space → ℝ} {L R : ℕ}

open Chain (sample newton)
open Duration (Window)

open Chain (coefficient)
open Metric

variable {w : Window} {p : ℕ}

variable {v r : ℝ}

open Weight (orders)

variable {s : ℝ} {z w : ℂ}

theorem phase_norm (hδ : 0 < δ) (z : ℂ) :
    ‖phase δ z‖ = ‖z‖ ^ 2 / (‖z‖ ^ 2 + δ) := by
  rw [phase, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem phase_le (hδ : 0 < δ) (z : ℂ) : ‖phase δ z‖ ≤ 1 := by
  rw [phase_norm hδ, div_le_iff₀ (by positivity)]
  linarith

theorem phase_loss (hδ : 0 < δ) (z : ℂ) : ‖phase δ z‖ + loss δ z = 1 := by
  rw [phase_norm hδ, loss, ← add_div, div_self (by positivity)]

theorem phase_mul (hδ : 0 < δ) (z : ℂ) :
    phase δ z * ((‖z‖ ^ 2 + δ : ℝ) : ℂ) = z ^ 2 :=
  div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (by positivity))

theorem phase_close_le (hs : 0 < s) (hw : ‖w‖ ≤ ‖z‖) :
    ‖phase (s ^ 2) z - phase (s ^ 2) w‖ ≤ 2 / s * ‖z - w‖ := by
  have hs2 := sq_pos_of_pos hs
  let a := ‖z‖ ^ 2 + s ^ 2
  let b := ‖w‖ ^ 2 + s ^ 2
  have ha : 0 < a := by dsimp only [a]; positivity
  have hq : (phase (s ^ 2) z - phase (s ^ 2) w) * (a:ℂ) =
      (z ^ 2 - w ^ 2) + phase (s ^ 2) w * ((b - a : ℝ) : ℂ) := by
    rw [sub_mul, Complex.ofReal_sub, mul_sub, phase_mul hs2 z, phase_mul hs2 w]
    ring
  have h1 : ‖z ^ 2 - w ^ 2‖ ≤ 2 * ‖z‖ * ‖z - w‖ := by
    rw [sq_sub_sq, norm_mul]
    exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (by linarith)) (norm_nonneg _)
  have h2 : |b - a| ≤ 2 * ‖z‖ * ‖z - w‖ := by
    rw [abs_sub_comm, show a - b = (‖z‖ + ‖w‖) * (‖z‖ - ‖w‖) by dsimp only [a,b]; ring,
      abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul (by linarith) (abs_norm_sub_norm_le _ _) (abs_nonneg _) (by positivity)
  apply le_of_mul_le_mul_right _ ha
  have hn : ‖(a:ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
  conv_lhs => rw [← hn, ← norm_mul, hq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (add_le_add h1 ((mul_le_of_le_one_left (abs_nonneg _) (phase_le hs2 w)).trans h2)).trans ?_
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hs]
  dsimp only [a]
  nlinarith [mul_nonneg (sq_nonneg (‖z‖ - s)) (norm_nonneg (z-w))]

theorem phase_close (hs : 0 < s) (z w : ℂ) :
    ‖phase (s ^ 2) z - phase (s ^ 2) w‖ ≤ 2 / s * ‖z - w‖ := by
  rcases le_total ‖w‖ ‖z‖ with h | h
  · exact phase_close_le hs h
  · rw [norm_sub_rev, norm_sub_rev z w]
    exact phase_close_le hs h

theorem residual_eq (v : ℝ) (P : Polynomial ℝ) (w : ℂ) :
    residual v P w = 1 - ‖w‖ ^ 2 * (P.eval (fraction v w) / v) := by
  rw [residual, fraction]
  ring

theorem phase_substitute (hδ : 0 < δ) (v : ℝ) (P : Polynomial ℝ) (w : ℂ) :
    ‖phase δ w - substitute v P w‖ ≤ |residual v P w| + δ * |P.eval (fraction v w) / v| := by
  let p := P.eval (fraction v w) / v
  have h1 : phase δ w - substitute v P w =
      phase δ w * ((residual v P w - δ * p : ℝ) : ℂ) := by
    rw [residual_eq, substitute]
    change phase δ w - w ^ 2 * (p : ℂ) = phase δ w * ((1 - ‖w‖ ^ 2 * p - δ * p : ℝ) : ℂ)
    rw [show (1 - ‖w‖ ^ 2 * p - δ * p) = 1 - (‖w‖ ^ 2 + δ) * p by ring, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_mul, mul_sub, mul_one, ← mul_assoc, phase_mul hδ]
  rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (abs_nonneg _) (phase_le hδ _)).trans ((abs_sub _ _).trans_eq ?_)
  rw [abs_mul, abs_of_pos hδ]

theorem residual_loss (hδ : 0 < δ) (z w : ℂ) (v : ℝ) (P : Polynomial ℝ) :
    loss δ z ≤ |residual v P w| + ‖phase δ z - substitute v P w‖ := by
  have h1 : 1 - ‖substitute v P w‖ ≤ |residual v P w| := by
    rw [residual_eq, substitute, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)) _).trans
      (le_abs_self _)
  have h2 := norm_sub_norm_le (substitute v P w) (phase δ z)
  rw [norm_sub_rev] at h2
  linarith [phase_loss hδ z]

theorem planar_error (hs : 0 < s) (z w D : ℂ) (v : ℝ) (P : Polynomial ℝ) :
    planar (s ^ 2) z D ≤ (D * conj (substitute v P w)).re +
      ‖D‖ * (4 / s * ‖z - w‖ + 3 * |residual v P w| + 2 * s ^ 2 * |P.eval (fraction v w) / v|) := by
  have h1 := (norm_sub_le_norm_sub_add_norm_sub (phase (s ^ 2) z) (phase (s ^ 2) w)
    (substitute v P w)).trans (add_le_add (phase_close hs z w)
      (phase_substitute (sq_pos_of_pos hs) v P w))
  have h2 := Complex.re_le_norm (D * conj (phase (s ^ 2) z - substitute v P w))
  rw [norm_mul, Complex.norm_conj, map_sub, mul_sub, Complex.sub_re] at h2
  have h3 : ‖phase (s ^ 2) z - substitute v P w‖ + loss (s ^ 2) z ≤
      4 / s * ‖z - w‖ + 3 * |residual v P w| + 2 * s ^ 2 * |P.eval (fraction v w) / v| := by
    rw [show 4 / s = 2 * (2 / s) by ring]
    linarith [residual_loss (sq_pos_of_pos hs) z w v P]
  rw [planar]
  linarith [mul_le_mul_of_nonneg_left h3 (norm_nonneg D)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit
end

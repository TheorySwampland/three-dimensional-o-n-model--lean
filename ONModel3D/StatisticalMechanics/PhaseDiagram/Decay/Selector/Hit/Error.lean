module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Regular
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Projection
import Mathlib.Tactic

/-! Integrated error of replacing the actual predicted direction by a polynomial
of the approximating magnetic window, plateau/hit.md (3)–(4). The three errors
are the magnetic prediction error, the residual of the polynomial, and the
regularization. -/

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

variable {s τ : ℝ}

theorem planar_majorant (hs : 0 < s) (hτ : 0 < τ) (z w D : ℂ) (v : ℝ) (P : Polynomial ℝ) :
    planar (s ^ 2) z D ≤ (D * conj (substitute v P w)).re + 3 * τ * ‖D‖ ^ 2 +
      τ⁻¹ * ((4 / s) ^ 2 * ‖z - w‖ ^ 2 + 9 * residual v P w ^ 2 +
        (2 * s ^ 2 / v) ^ 2 * P.eval (fraction v w) ^ 2) := by
  refine (planar_error hs z w D v P).trans ?_
  rw [mul_add ‖D‖, mul_add ‖D‖]
  have h1 := young hτ ‖D‖ (4 / s * ‖z - w‖)
  have h2 := young hτ ‖D‖ (3 * |residual v P w|)
  have h3 := young hτ ‖D‖ (2 * s ^ 2 * |P.eval (fraction v w) / v|)
  rw [mul_pow] at h1
  rw [mul_pow, sq_abs] at h2
  rw [mul_pow, sq_abs, div_pow] at h3
  rw [div_pow (2 * s ^ 2)]
  simp only [div_eq_mul_inv] at h1 h3 ⊢
  linarith

theorem integral_error (ν : ProbabilityMeasure (SpinConfiguration N)) (P : Polynomial ℝ)
    (v : ℝ) (hs : 0 < s) (hτ : 0 < τ) {Z W D : SpinConfiguration N → ℂ}
    (hZ : Continuous Z) (hW : Continuous W) (hD : Continuous D) :
    ∫ σ, planar (s ^ 2) (Z σ) (D σ) ∂ν.toMeasure ≤
      pairing ν D (fun σ => substitute v P (W σ)) + 3 * τ * square ν D +
        τ⁻¹ * ((4 / s) ^ 2 * square ν (Z - W) +
          9 * (∫ σ, residual v P (W σ) ^ 2 ∂ν.toMeasure) +
          (2 * s ^ 2 / v) ^ 2 * ∫ σ, P.eval (fraction v (W σ)) ^ 2 ∂ν.toMeasure) := by
  have c₁ : Continuous fun σ => (D σ * conj (substitute v P (W σ))).re :=
    Complex.continuous_re.comp
      (hD.mul (Complex.continuous_conj.comp ((continuous_substitute _ _).comp hW)))
  have c₂ : Continuous fun σ => 3 * τ * ‖D σ‖ ^ 2 := continuous_const.mul (hD.norm.pow 2)
  have c₃ : Continuous fun σ => (4 / s) ^ 2 * ‖(Z - W) σ‖ ^ 2 :=
    continuous_const.mul ((hZ.sub hW).norm.pow 2)
  have c₄ : Continuous fun σ => 9 * residual v P (W σ) ^ 2 :=
    continuous_const.mul (((continuous_residual _ _).comp hW).pow 2)
  have c₅ : Continuous fun σ => (2 * s ^ 2 / v) ^ 2 * P.eval (fraction v (W σ)) ^ 2 :=
    continuous_const.mul ((P.continuous.comp ((continuous_fraction _).comp hW)).pow 2)
  have c₆ := (c₃.fun_add c₄).fun_add c₅
  have c₇ := c₁.fun_add c₂
  have c₈ := (continuous_const (y := τ⁻¹)).fun_mul c₆
  refine (integral_mono (compact_integrable (planar_continuous (sq_pos_of_pos hs) hZ hD))
    (compact_integrable (c₇.fun_add c₈)) (fun σ => planar_majorant hs hτ (Z σ) (W σ) (D σ) v P)
    ).trans_eq ?_
  rw [integral_add (compact_integrable c₇) (compact_integrable c₈),
    integral_add (compact_integrable c₁) (compact_integrable c₂), integral_const_mul, integral_const_mul,
    integral_add (compact_integrable (c₃.fun_add c₄)) (compact_integrable c₅),
    integral_add (compact_integrable c₃) (compact_integrable c₄),
    integral_const_mul, integral_const_mul, integral_const_mul]
  rfl

/-- The polynomial test pairs with the double label itself. -/
theorem error_bound (hD : Reads ν B (label i j ν R) X)
    (hY : Continuous Y) (hB : (sample R L f).support ⊆ B)
    (P : Polynomial ℝ) (v : ℝ) (hs : 0 < s) (hτ : 0 < τ) :
    ∫ σ, planar (s ^ 2) (Y σ) (X σ) ∂ν.toMeasure ≤
      pairing ν (label i j ν R) (fun σ => substitute v P (wave i j ν R L f σ)) +
        3 * τ * square ν X + τ⁻¹ * ((4 / s) ^ 2 * square ν (Y - wave i j ν R L f) +
          9 * (∫ σ, residual v P (wave i j ν R L f σ) ^ 2 ∂ν.toMeasure) +
          (2 * s ^ 2 / v) ^ 2 * ∫ σ, P.eval (fraction v (wave i j ν R L f σ)) ^ 2 ∂ν.toMeasure) := by
  have hE := integral_error ν P v hs hτ hY (continuous_wave (i := i) (j := j) (ν := ν)
    (R := R) (L := L) (f := f)) hD.continuous
  rwa [hD.eq (fun σ => substitute v P (wave i j ν R L f σ)) ((continuous_substitute v P).comp continuous_wave)
    (fun _ _ he => congrArg (substitute v P) (wave_depends hB he))] at hE

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit
end

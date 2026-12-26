module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Signed
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Polynomial
import Mathlib.Tactic

/-! Testing a fixed magnetic window by a polynomial in its squared norm, in
units of its limiting variance. The two estimates needed by the direction
argument involve the same size-biased moments as the selector. -/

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

/-- Magnetic squared norm in units of the limiting variance. -/
def fraction (v : ℝ) (z : ℂ) : ℝ := ‖z‖ ^ 2 / v

theorem continuous_fraction (v : ℝ) : Continuous (fraction v) := (continuous_norm.pow 2).div_const v

def residual (v : ℝ) (P : Polynomial ℝ) (z : ℂ) : ℝ :=
  1 - fraction v z * P.eval (fraction v z)

theorem continuous_residual (v : ℝ) (P : Polynomial ℝ) : Continuous (residual v P) :=
  continuous_const.sub ((continuous_fraction v).mul (P.continuous.comp (continuous_fraction v)))

def substitute (v : ℝ) (P : Polynomial ℝ) (z : ℂ) : ℂ :=
  z ^ 2 * ((P.eval (fraction v z) / v : ℝ) : ℂ)

theorem continuous_substitute (v : ℝ) (P : Polynomial ℝ) : Continuous (substitute v P) :=
  (continuous_id.pow 2).mul (Complex.continuous_ofReal.comp
    ((P.continuous.comp (continuous_fraction v)).div_const v))

theorem polynomial_limit (ν : ProbabilityMeasure (SpinConfiguration N))
    {A T : ℕ → SpinConfiguration N → ℝ} (hA : ∀ R, Continuous (A R)) (hT : ∀ R, Continuous (T R))
    {m : ℕ → ℝ} (h : ∀ p, Tendsto (fun R => ∫ σ, A R σ * T R σ ^ p ∂ν.toMeasure)
      atTop (𝓝 (m p))) (P : Polynomial ℝ) :
    Tendsto (fun R => ∫ σ, A R σ * P.eval (T R σ) ∂ν.toMeasure)
      atTop (𝓝 (P.sum fun p a => a * m p)) := by
  refine (tendsto_finsetSum P.support fun p _ => (h p).const_mul (P.coeff p)).congr fun R => ?_
  simp only [← integral_const_mul]
  have hi (p : ℕ) : Integrable (fun σ => P.coeff p * (A R σ * T R σ ^ p)) ν.toMeasure :=
    compact_integrable (continuous_const.mul ((hA R).mul ((hT R).pow _)))
  rw [← integral_finsetSum _ fun p _ => hi p]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [Polynomial.eval_eq_sum, Polynomial.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem orders_shift (P : Polynomial ℝ) :
    orders (Polynomial.X * P) = P.sum fun p a => a * ((p + 2).factorial : ℝ) := by
  rw [← (Weight.integral_polynomial _).2]
  have h1 (t : ℝ) : (Polynomial.X * P).eval t = ∑ p ∈ P.support, P.coeff p * t ^ (p + 1) := by
    rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_eq_sum, Polynomial.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [pow_succ]; ring
  simp only [h1]
  rw [integral_finsetSum _ fun p _ => (Weight.moment (p+1)).1.const_mul _, Polynomial.sum]
  exact Finset.sum_congr rfl fun p _ => by rw [integral_const_mul, (Weight.moment _).2]

/-- A finite bound for the mean squared polynomial. -/
def allowance (P : Polynomial ℝ) : ℝ :=
  |(P ^ 2).sum fun p a => a * (p.factorial : ℝ)| + 1

theorem allowance_pos (P : Polynomial ℝ) : 0 < allowance P := by unfold allowance; positivity

section Limit

variable (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
  (hq : Combine.Quadratic ν) (hr : Chain.IsFree i j ν) (hf : Continuous f)
  (hL : 1 ≤ L) (hs : tsupport f ⊆ ball 0 L) (hv : 0 < v) (he : pair f f = v)
include hN h hij hq hr hf hL hs hv he

theorem fraction_limit (p : ℕ) :
    Tendsto (fun R => ∫ σ, fraction v (wave i j ν R L f σ) ^ p ∂ν.toMeasure)
      atTop (𝓝 (p.factorial : ℝ)) := by
  have ht := (raw_limit hN h hij hq hr hf hL hs p).div_const (v ^ p)
  rw [he, mul_div_cancel_right₀ _ (pow_ne_zero _ hv.ne')] at ht
  simpa only [raw, fraction, div_pow, integral_div] using ht

theorem allowance_le (P : Polynomial ℝ) :
    ∀ᶠ R : ℕ in atTop, (∫ σ, P.eval (fraction v (wave i j ν R L f σ)) ^ 2 ∂ν.toMeasure) ≤ allowance P := by
  have ht := polynomial_limit ν (A := fun _ _ => 1) (T := fun R σ => fraction v (wave i j ν R L f σ))
    (fun _ => continuous_const) (fun _ => (continuous_fraction v).comp continuous_wave)
    (m := fun p => (p.factorial : ℝ))
    (fun p => by simpa only [one_mul] using fraction_limit hN h hij hq hr hf hL hs hv he p) (P ^ 2)
  simp only [one_mul, Polynomial.eval_pow] at ht
  exact ht.eventually_le_const ((le_abs_self _).trans_lt (lt_add_of_pos_right _ one_pos))

theorem residual_limit (P : Polynomial ℝ) :
    Tendsto (fun R => ∫ σ, residual v P (wave i j ν R L f σ) ^ 2 ∂ν.toMeasure)
      atTop (𝓝 (1 + orders (penalty P))) := by
  let T R σ := fraction v (wave i j ν R L f σ)
  have hc (R : ℕ) : Continuous (T R) := (continuous_fraction v).comp continuous_wave
  have ht := polynomial_limit ν hc hc (m := fun p => ((p+1).factorial : ℝ)) (fun p => by
    simpa only [pow_succ', T] using fraction_limit hN h hij hq hr hf hL hs hv he (p+1)) (penalty P)
  refine (ht.const_add 1).congr fun R => ?_
  have hi : Integrable (fun σ => T R σ * (penalty P).eval (T R σ)) ν.toMeasure :=
    compact_integrable ((hc R).mul ((penalty P).continuous.comp (hc R)))
  have h1 : (∫ _ : SpinConfiguration N, (1:ℝ) ∂ν.toMeasure) = 1 := by simp
  refine (congrArg (· + _) h1.symm).trans ?_
  rw [← integral_add (integrable_const _) hi]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [eval_penalty, residual, T]
  ring

end Limit

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit
end

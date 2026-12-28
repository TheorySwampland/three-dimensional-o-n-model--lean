module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform even moments of a magnetic trial

The quadratic spin form with the absolute constant coefficient equals
the actual second moment of the full vector. Apply the free-state
magnetic moment estimate in each coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse

open MeasureTheory Finset StatisticalMechanics
open NonGaussian (betaChi)
open Budget.Trial

open Critical PhaseDiagram
open Stress.Fixed.Construction.SmallWindow (even_moment_le)

variable {ν : Channel.State} {L : ℝ}

theorem reading_form (hν : IsFreeBoundaryState betaChi ν) (F : Finset Site) (a : ℝ) :
    spinForm ν F (fun _ => |a/F.card|) =
      ∫ σ, ‖Relay.reading F a σ‖^2 ∂ν.toMeasure := by
  rw [Relay.reading_square,spinForm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← sq,sq_abs,Thermal.Dose.pair,
    integral_spin_inner_eq (NonGaussian.Threshold.state_of_free hν).stationary]

theorem planar_power (v : EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    (4 * ‖v‖)^(2*n) ≤ (32:ℝ)^n * ∑ i : Fin 2, |v i|^(2*n) := by
  have hm : ‖v‖^2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  rw [pow_mul,mul_pow,hm,Fin.sum_univ_two]
  simp only [pow_mul,sq_abs]
  rcases le_total (v 0 ^ 2) (v 1 ^ 2) with h|h
  · refine le_trans (b := 32^n * (v 1 ^ 2)^n) ?_
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity))
    rw [← mul_pow (32:ℝ)]
    exact pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 4^2 * (v 0 ^ 2 + v 1 ^ 2))
      (by linarith : 4^2 * (v 0 ^ 2 + v 1 ^ 2) ≤ 32 * v 1 ^ 2) n
  refine le_trans (b := 32^n * (v 0 ^ 2)^n) ?_
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))
  rw [← mul_pow (32:ℝ)]
  exact pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 4^2 * (v 0 ^ 2 + v 1 ^ 2))
    (by linarith : 4^2 * (v 0 ^ 2 + v 1 ^ 2) ≤ 32 * v 0 ^ 2) n

theorem even (hν : IsFreeBoundaryState betaChi ν) (F : Finset Site) (a : ℝ)
    (hL : 0 ≤ L) (hb : (∫ σ, ‖Relay.reading F a σ‖^2 ∂ν.toMeasure) ≤ L) (k : ℕ) :
    (∫ σ, (4 * ‖Relay.reading F a σ‖)^(2*k) ∂ν.toMeasure) ≤
      (32:ℝ)^k * (4 * (4 * Real.exp 1 * k)^k * L^k) := by
  have hh := (reading_form hν F a).trans_le hb
  have hu (i : Fin 2) : (∫ σ, |Relay.reading F a σ i|^(2*k) ∂ν.toMeasure) ≤
      2 * (4 * Real.exp 1 * k)^k * L^k := by
    simpa only [Relay.reading_apply,Finset.mul_sum] using
      even_moment_le (c := fun _ => a / F.card) hν hL hh i k
  have hc : Continuous fun σ => (4 * ‖Relay.reading F a σ‖)^(2*k) :=
    (continuous_const.mul (Relay.continuous_reading F a).norm).pow _
  have ht (i : Fin 2) : Continuous fun σ => |Relay.reading F a σ i|^(2*k) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (Relay.continuous_reading F a)).abs.pow _
  have hi (i : Fin 2) := (ht i).integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)
  have hs := integrable_finsetSum univ fun i _ => hi i
  refine (integral_mono (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hs.const_mul ((32:ℝ)^k)) (fun σ => planar_power _ k)).trans ?_
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i),Fin.sum_univ_two]
  exact mul_le_mul_of_nonneg_left ((add_le_add (hu 0) (hu 1)).trans_eq (by ring)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse
end

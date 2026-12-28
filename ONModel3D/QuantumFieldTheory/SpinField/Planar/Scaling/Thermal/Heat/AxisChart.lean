module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Probe
public import NonzeroQFT.RegularityHolomorphicLimit
import Mathlib.Analysis.Complex.RealDeriv

/-! Cauchy estimates for the real dilation of the axis test. The
spectral extension of the large-distance part of the separation
occupies the same half-plane for every outer radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Axis

open Metric Filter Set
open scoped Topology

/-- The displacements for which the remaining half of the gap is positive. -/
def half : Set ℂ := {z | -(1/2:ℝ) < z.re}

theorem opened : IsOpen half := isOpen_lt continuous_const Complex.continuous_re

theorem ball_subset {x : ℝ} (hx : 0 ≤ x) : closedBall (x : ℂ) (1/4) ⊆ half := by
  intro z hz
  rw [mem_closedBall, dist_eq_norm] at hz
  have hh := (abs_le.mp ((Complex.abs_re_le_norm _).trans hz)).1
  rw [Complex.sub_re, Complex.ofReal_re] at hh
  change -(1/2:ℝ) < z.re
  linarith

theorem real_mem {x : ℝ} (hx : 0 ≤ x) : (x : ℂ) ∈ half :=
  ball_subset hx (mem_closedBall_self (by norm_num))

variable {F : ℂ → ℂ} {f : ℝ → ℝ} {K : ℝ}

private theorem trace (hd : DifferentiableOn ℂ F half)
    (he : ∀ x ∈ Icc (0:ℝ) 1, F x = f x) (n : ℕ) :
    EqOn (iteratedDerivWithin n f (Icc 0 1))
      (fun x : ℝ => (iteratedDeriv n F x).re) (Icc 0 1) := by
  induction n with
  | zero =>
    intro x hx
    simp only [iteratedDerivWithin_zero,iteratedDeriv_zero,he x hx,Complex.ofReal_re]
  | succ n ih =>
    intro x hx
    have ha : AnalyticAt ℂ (iteratedDeriv n F) x := by
      clear ih
      induction n with
      | zero =>
        rw [iteratedDeriv_zero]
        exact hd.analyticOnNhd opened _ (real_mem hx.1)
      | succ n hi =>
        rw [iteratedDeriv_succ]
        exact hi.deriv
    rw [iteratedDerivWithin_succ, derivWithin_congr ih (ih hx), iteratedDeriv_succ]
    exact ha.differentiableAt.hasDerivAt.real_of_complex.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one x hx)

/-- A bounded analytic extension implies a scale-independent bound
on the fixed-order derivative, including the two endpoints. -/
theorem probe (hd : DifferentiableOn ℂ F half) (hb : ∀ z ∈ half, ‖F z‖ ≤ K)
    (he : ∀ x ∈ Icc (0:ℝ) 1, F x = f x) (n : ℕ) :
    Probe n ((n+2).factorial * K / (1/4:ℝ) ^ (n+2)) f := by
  constructor
  · refine ContDiffOn.congr (f := fun x : ℝ => (F x).re) (fun x hx => ?_)
      (fun x hx => by rw [he x hx,Complex.ofReal_re])
    exact (hd.analyticOnNhd opened _ (real_mem hx.1)).contDiffAt.real_of_complex.contDiffWithinAt
  · intro x hx
    rw [trace hd he (n+2) hx, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans
      (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (n+2)
        (by norm_num : 0 < (1/4:ℝ)) (hd.diffContOnCl_ball (ball_subset hx.1))
        (fun z hz => hb _ (ball_subset hx.1 (sphere_subset_closedBall hz))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Axis

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Ball
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Liouville

/-! Convert a fixed complex disk for the localized heat probe to
one-sided Taylor bounds. This uses a neighborhood of the measured
interval only. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Ball

open Metric Set

private theorem interior {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    closedBall (x : ℂ) (1/2) ⊆ ball 0 2 := by
  refine closedBall_subset_ball' ?_
  rw [dist_zero_right,Complex.norm_real,Real.norm_of_nonneg hx.1]
  linarith [hx.2]

private theorem trace {F : ℂ → ℂ} {f : ℝ → ℝ}
    (hF : DifferentiableOn ℂ F (ball 0 2))
    (he : EqOn f (fun x : ℝ => (F x).re) (Icc 0 1)) (n : ℕ) :
    EqOn (iteratedDerivWithin n f (Icc 0 1))
      (fun x : ℝ => (iteratedDeriv n F x).re) (Icc 0 1) := by
  induction n generalizing F f with
  | zero => simpa only [iteratedDerivWithin_zero,iteratedDeriv_zero] using he
  | succ n ih =>
    simp only [iteratedDerivWithin_succ',iteratedDeriv_succ']
    refine ih (hF.deriv isOpen_ball) (fun x hx => ?_)
    have hmem := interior hx (mem_closedBall_self (by norm_num))
    have hd := hF.differentiableAt (isOpen_ball.mem_nhds hmem)
    rw [derivWithin_congr he (he hx)]
    exact hd.hasDerivAt.real_of_complex.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one x hx)

theorem probe_of_disk {F : ℂ → ℂ} {f : ℝ → ℝ} {K : ℝ}
    (hd : DifferentiableOn ℂ F (ball 0 2))
    (hb : ∀ z ∈ ball (0 : ℂ) 2, ‖F z‖ ≤ K)
    (he : ∀ x ∈ Icc (0:ℝ) 1, F x = f x) (n : ℕ) :
    Probe n ((n+2).factorial * K / (1/2:ℝ) ^ (n+2)) f := by
  have ht : EqOn f (fun x : ℝ => (F x).re) (Icc 0 1) := by
    intro x hx
    simp only [he x hx,Complex.ofReal_re]
  constructor
  · refine ContDiffOn.congr (f := fun x : ℝ => (F x).re) (fun x hx => ?_) ht
    have hmem := interior hx (mem_closedBall_self (by norm_num))
    exact (hd.analyticOnNhd isOpen_ball _ hmem).contDiffAt.real_of_complex.contDiffWithinAt
  · intro x hx
    rw [trace hd ht (n+2) hx,Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans
      (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (n+2)
        (by norm_num : 0 < (1/2:ℝ)) (hd.diffContOnCl_ball (interior hx))
        (fun z hz => hb _ (interior hx (sphere_subset_closedBall hz))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Ball

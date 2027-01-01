module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Quadratic.Slope
import Mathlib.Tactic.Ring

/-! A signed square substitution kills odd coefficients and reads even ones from the original physical coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Quadratic

open Reference Finset Filter Metric
open scoped Classical Topology

variable {A : Type} [MeasurableSpace A] {σ δ K : ℝ} {t : ℂ}
    {f : ℂ → ℂ} {Z : Tilt A} {T : ℕ → Tilt A} {v : A → ℂ → ℂ}

theorem pull_shift (hf : AnalyticAt ℂ f 0) (σ : ℝ) (k : ℕ) (hk : 0 < k) :
    jet (pull σ f) k =
      if 2 ≤ k then σ * jet (pull σ (dslope f 0)) (k-2) else 0 := by
  have he : pull σ f = fun z => f 0 + z^2 * (σ * pull σ (dslope f 0) z) := by
    funext z
    rw [pull,Function.comp_apply,slope_eq f (path σ z),pull,Function.comp_apply,path]
    ring
  have ht : AnalyticAt ℂ (fun z => (σ:ℂ) * pull σ (dslope f 0) z) 0 :=
    analyticAt_const.mul (pull_zero (hf.dslope 0) σ)
  rw [he,jet_shift ht _ _ _ hk,jet_mul]

theorem even (hf : AnalyticAt ℂ f 0) (σ : ℝ) (k : ℕ) :
    jet (pull σ f) (2*k) = σ^k * jet f k := by
  induction k generalizing f with
  | zero => simp [zero_jet,pull,path_zero]
  | succ k ih =>
    rw [pull_shift hf _ _ (by omega),ite_eq_left (by omega),
      show 2*(k+1)-2 = 2*k by omega,ih (hf.dslope 0),jet_slope hf,pow_succ',mul_assoc]

theorem odd (hf : AnalyticAt ℂ f 0) (σ : ℝ) (k : ℕ) : jet (pull σ f) (2*k+1) = 0 := by
  induction k generalizing f with
  | zero => rw [pull_shift hf _ _ (by omega),ite_eq_right (by omega)]
  | succ k ih =>
    rw [pull_shift hf _ _ (by omega),ite_eq_left (by omega),
      show 2*(k+1)+1-2 = 2*k+1 by omega,ih (hf.dslope 0),mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Quadratic
end

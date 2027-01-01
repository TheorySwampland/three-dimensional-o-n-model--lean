module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Quadratic.Path
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Extract Taylor coefficients by removing the constant term and dividing by the coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Quadratic

open Reference Finset Filter Metric
open scoped Classical Topology

variable {A : Type} [MeasurableSpace A] {σ δ K : ℝ} {t : ℂ}
    {f : ℂ → ℂ} {Z : Tilt A} {T : ℕ → Tilt A} {v : A → ℂ → ℂ}

theorem zero_jet (f : ℂ → ℂ) : jet f 0 = (f 0).re := by simp [jet,coeff]

theorem constant_jet (r : ℂ) {k : ℕ} (hk : 0 < k) : jet (fun _ => r) k = 0 := by
  rw [jet,coeff,iteratedDeriv_const,ite_eq_right hk.ne',mul_zero,Complex.zero_re]

theorem jet_mul (σ : ℝ) (f : ℂ → ℂ) (k : ℕ) :
    jet (fun z => (σ:ℂ) * f z) k = σ * jet f k := by
  simp only [jet,coeff,iteratedDeriv_const_mul_field]
  rw [mul_left_comm,Complex.re_ofReal_mul]

theorem jet_shift (hf : AnalyticAt ℂ f 0) (r : ℂ) (m k : ℕ) (hk : 0 < k) :
    jet (fun z => r + z^m * f z) k = if m ≤ k then jet f (k-m) else 0 := by
  have h : AnalyticAt ℂ ((fun z : ℂ => z^m) * f) 0 := (analyticAt_id.pow _).mul hf
  change jet ((fun _ => r) + (fun z : ℂ => z^m) * f) k = _
  rw [jet_add analyticAt_const h,constant_jet _ hk,zero_add,Attach.shift_order hf]

theorem slope_eq (f : ℂ → ℂ) (z : ℂ) : f z = f 0 + z * dslope f 0 z := by
  have h := sub_smul_dslope f 0 z
  rw [sub_zero,smul_eq_mul] at h
  rw [h]; ring

theorem jet_slope (hf : AnalyticAt ℂ f 0) (k : ℕ) : jet (dslope f 0) k = jet f (k+1) := by
  have h : f = fun z => f 0 + z^1 * dslope f 0 z := funext fun z => by
    rw [pow_one]
    exact slope_eq f z
  conv_rhs => rw [h]
  rw [jet_shift (hf.dslope 0) _ _ _ (Nat.succ_pos _),ite_eq_left (by omega),show k.succ - 1 = k by omega]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Quadratic
end

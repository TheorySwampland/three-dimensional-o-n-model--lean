module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Square
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Compare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-! Recover the real Laplace target as a squared norm over a dominated spectrum. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson

open MeasureTheory Set Filter
open scoped Topology ContDiff
open Spectral


variable {b q C : ℝ} {σ : Measure ℝ}

/-- The translated magnetic Laplace table evaluated with the fixed probe row. -/
noncomputable def target (q b : ℝ) (σ : Measure ℝ) (s : ℝ) : ℝ :=
  Real.exp (q*s) * ∫ x : ℝ, Real.exp (-(2*b*Real.exp s*x)) ∂σ

theorem target_eq (hq : 0 < q) (hb : 0 < b)
    (h : σ ≤ ENNReal.ofReal C • weight q) (s : ℝ) :
    target q b σ s = ‖transfer q h (reference q b 0 s)‖^2 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (q/2)
  have ht : q < 2*(k : ℝ) := (div_lt_iff₀' (by norm_num)).mp hk
  obtain ⟨D,_,hd⟩ := model_bound hb k
  let F := transfer q h (reference q b 0 s)
  have hm : Continuous (model b 0) :=
    continuous_iff_continuousAt.mpr fun t => (model_deriv b 0 t).continuousAt
  have ha : F =ᵐ[σ] fun x =>
      Real.exp (q*s/2) • model b 0 (s + Real.log x) := by
    refine (transfer_apply q h _).trans ((Measure.absolutelyContinuous_of_le_smul h).ae_eq ?_)
    rw [reference]
    exact (Lp.coeFn_smul (Real.exp (q*s/2)) (spectral q (model b 0) s)).trans ((log_apply hq ht _ hm (hd 0 (by decide)) s).const_smul (Real.exp (q*s/2)))
  change _ = ‖F‖^2
  rw [target,← real_inner_self_eq_norm_sq,L2.inner_def,← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ha,show ∀ᵐ x ∂σ, 0 < x from (Measure.absolutelyContinuous_of_le_smul h).ae_le (Spectral.positive q)] with x hx hx'
  rw [hx,real_inner_self_eq_norm_sq,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,
    model_zero,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.exp_add,Real.exp_log hx',mul_pow,← Real.exp_natCast_mul,← Real.exp_natCast_mul]
  push_cast
  congr 2 <;> ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson

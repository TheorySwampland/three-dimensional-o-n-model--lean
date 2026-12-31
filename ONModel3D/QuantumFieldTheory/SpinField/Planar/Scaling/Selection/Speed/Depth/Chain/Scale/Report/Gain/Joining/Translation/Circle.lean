module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Jet
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reading coefficients and real expectations on a fixed parameter disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Reference Reflect.Readout
open scoped Classical Topology

open Metric

variable {f g : ℂ → ℂ} {R s B : ℝ}

theorem jet_const (c : ℝ) (f : ℂ → ℂ) (k : ℕ) :
    jet (fun z => c * f z) k = c * jet f k := by
  unfold jet coeff
  rw [iteratedDeriv_const_mul_field,mul_left_comm,Complex.re_ofReal_mul]

theorem jet_le (hf : DifferentiableOn ℂ f (ball 0 s)) (hR : 0 < R) (hs : R < s)
    (hb : ∀ z ∈ sphere (0:ℂ) R, ‖f z‖ ≤ B) (k : ℕ) : |jet f k| ≤ B/R^k := by
  have hd := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR
    (hf.diffContOnCl_ball (closedBall_subset_ball hs)) hb
  refine (Complex.abs_re_le_norm (coeff f k)).trans ?_
  rw [coeff,norm_mul,norm_inv,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (k.factorial:ℝ)⁻¹)).trans_eq ?_
  have hk : (k.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp

theorem jet_distance (hf : DifferentiableOn ℂ f (ball 0 s))
    (hg : DifferentiableOn ℂ g (ball 0 s)) (hR : 0 < R) (hs : R < s)
    (hb : ∀ z ∈ sphere (0:ℂ) R, ‖f z - g z‖ ≤ B) (k : ℕ) :
    |jet f k - jet g k| ≤ B/R^k := by
  have hz : (0:ℂ) ∈ ball 0 s := mem_ball_self (hR.trans hs)
  have ha := hf.analyticOnNhd isOpen_ball 0 hz
  have hb' := hg.analyticOnNhd isOpen_ball 0 hz
  rw [jet,jet,← Complex.sub_re,← coeff_sub ha hb']
  exact jet_le (hf.sub hg) hR hs hb k

theorem jet_series (hf : DifferentiableOn ℂ f (ball 0 s)) {t : ℝ} (ht : |t| < s) :
    HasSum (fun k => jet f k * t^k) (f t).re := by
  have hz : (t:ℂ) ∈ ball 0 s := by simpa [Real.norm_eq_abs] using ht
  have h := Complex.reCLM.hasSum (Complex.hasSum_taylorSeries_on_ball hf hz)
  refine h.congr_fun fun k => ?_
  simp only [Complex.reCLM_apply,smul_eq_mul,sub_zero,jet,coeff]
  rw [mul_left_comm,← Complex.ofReal_pow,Complex.re_ofReal_mul,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end

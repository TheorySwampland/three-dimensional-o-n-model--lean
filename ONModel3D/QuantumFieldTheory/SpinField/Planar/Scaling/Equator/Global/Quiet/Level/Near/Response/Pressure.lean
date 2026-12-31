module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Response.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Mean.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Susceptibility
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Positive increments give the upper tail at arbitrary strength.
For centered exponential moments a negative increment is allowed
as long as the resulting background remains positive. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Response

open Critical Critical.Interaction MeasureTheory Real Set
open Collision (Window State)
open NonGaussian (betaChi)
open Sphere.Probe (partition mean pressure_deriv mean_mono response_bound cluster_regular
  smul_window sum_window diff_window valued partition_pos)

variable {ν : State} {S : LatticeFamily} {p a f g : RealTest} {Q : FieldLaw 2} {Δ : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hd : Scales Q Δ)

include hν hS hp hQ hd

local notation "P" => Rigid.normalizedLaw Q


theorem increment (ha : Window a) (hf : Window f) :
    log (partition P (a+f)) - log (partition P a) ∈
      Icc (mean P a f) (mean P a f + ‖valued (Sphere.calibrate hν hS hp hQ hd).2.1 f‖^2) := by
  have h := pressure_deriv (cluster_regular hν hS hp hQ) ha hf
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope
    (fun t : ℝ => log (partition P (a+t • f))) (fun t => mean P (a+t • f) f) zero_lt_one
    (continuous_iff_continuousAt.mpr fun t => (h t).continuousAt).continuousOn (fun t _ => h t)
  rw [one_smul,zero_smul,add_zero,sub_zero,div_one] at he
  rw [← he]
  have h₁ := (response_bound hν hS hp hQ hd ha hf hf).2
  have h₂ := mean_mono hν hS hp hQ (sum_window ha (smul_window ht.1.le hf))
    (sum_window ha hf) hf (fun x => add_le_add le_rfl (mul_le_of_le_one_left (hf.2 x) ht.2.le))
  refine ⟨sub_nonneg.mp (response_bound hν hS hp hQ hd ha hf (smul_window ht.1.le hf)).1,?_⟩
  rw [sq]
  linarith only [h₁,h₂]

theorem signed (ha : Window a) (hf : Window f) (hg : Window g) (hga : ∀ x, g x ≤ a x) :
    log (partition P (a-g+f)) - log (partition P a) ≤
      mean P a f - mean P a g + (‖valued (Sphere.calibrate hν hS hp hQ hd).2.1 f‖^2 + ‖valued (Sphere.calibrate hν hS hp hQ hd).2.1 g‖^2) := by
  have hk := diff_window hg ha hga
  have h₁ := (increment hν hS hp hQ hd hk hf).2
  have h₂ := (increment hν hS hp hQ hd hk hg).1
  have h₃ := (response_bound hν hS hp hQ hd hk hg hg).2
  have h₄ := mean_mono hν hS hp hQ hk ha hf (fun x => sub_le_self _ (hg.2 x))
  rw [sub_add_cancel] at h₂ h₃
  rw [sq ‖valued (Sphere.calibrate hν hS hp hQ hd).2.1 g‖]
  linarith only [h₁,h₂,h₃,h₄]

private theorem scale (t : ℝ) (ht : 0 ≤ t) (a f : RealTest) :
    mean P a (t • f) = t * mean P a f ∧ ‖valued (Sphere.calibrate hν hS hp hQ hd).2.1 (t • f)‖ = t * ‖valued (Sphere.calibrate hν hS hp hQ hd).2.1 f‖ := by
  constructor
  · rw [Sphere.Probe.mean,Sphere.Probe.mean]
    simp only [Sphere.Probe.field_smul,mul_assoc,integral_const_mul,mul_div_assoc]
  rw [MirrorCap.Mean.valued_smul,norm_smul,Real.norm_of_nonneg ht]

theorem positive_pressure (ha : Window a) (hf : Window f) {t : ℝ} (ht : 0 ≤ t) :
    partition P (a+t • f) ≤ partition P a * exp (t * mean P a f + (t*‖valued (Sphere.calibrate hν hS hp hQ hd).2.1 f‖)^2) := by
  have hr := cluster_regular hν hS hp hQ
  have h := (increment hν hS hp hQ hd ha (smul_window ht hf)).2
  obtain ⟨h₁,h₂⟩ := scale hν hS hp hQ hd t ht a f
  rw [h₁,h₂] at h
  rw [← div_le_iff₀' (partition_pos hr ha),← exp_log
    (div_pos (partition_pos hr (sum_window ha (smul_window ht hf))) (partition_pos hr ha)),
    exp_le_exp,log_div (partition_pos hr (sum_window ha (smul_window ht hf))).ne'
      (partition_pos hr ha).ne']
  exact h

theorem both_pressure (ha : Window a) (hf : Window f) (t : ℝ) :
    partition P (a+t • f) ≤ partition P a * exp (|t| * mean P a f + (|t| * ‖valued (Sphere.calibrate hν hS hp hQ hd).2.1 f‖)^2) := by
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h]
    exact positive_pressure hν hS hp hQ hd ha hf h
  have he : a+t • f = a- |t| • f := by rw [abs_of_nonpos h,neg_smul,sub_neg_eq_add]
  rw [he]
  exact (partition_sign (cluster_regular hν hS hp hQ) ha (smul_window (abs_nonneg t) hf)).trans
    (positive_pressure hν hS hp hQ hd ha hf (abs_nonneg t))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Response
end

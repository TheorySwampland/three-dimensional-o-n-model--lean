module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Envelope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The compactified kernel is a smooth factor times the inverse square. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson

open MeasureTheory Set Filter
open scoped ContDiff Topology

variable {b : ℝ}

theorem smooth_kernel (hb : 0 < b) : ContDiff ℝ ∞ (kernel b) := by
  unfold kernel
  exact contDiff_const.div (by fun_prop) (fun x => by positivity)

private theorem reciprocal (hb : 0 < b) (k : ℕ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ x : ℝ, x ≠ 0 →
      iteratedDeriv k (kernel b) x = x⁻¹^(k+2) * g x⁻¹ := by
  induction k with
  | zero =>
    refine ⟨fun z => b / (Real.pi * (1 + (b*z)^2)),
      contDiff_const.div (by fun_prop) (fun _ => by positivity),fun x hx => ?_⟩
    rw [iteratedDeriv_zero]
    unfold kernel
    simp only [mul_pow,inv_pow]
    field_simp
    ring
  | succ k ih =>
    obtain ⟨g,hg,he⟩ := ih
    have hd := (contDiff_infty_iff_deriv.mp hg).2
    refine ⟨fun z => -(((k:ℝ)+2)*g z + z*deriv g z),
      (contDiff_const.mul hg |>.add (contDiff_id.mul hd)).neg,fun x hx => ?_⟩
    have ha : iteratedDeriv k (kernel b) =ᶠ[𝓝 x] fun t => t⁻¹^(k+2)*g t⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds hx] with t ht
      exact he t ht
    have hu : HasDerivAt (fun x : ℝ => x⁻¹) (-(x⁻¹)^2) x := by
      simpa only [inv_pow] using hasDerivAt_inv hx
    have hv := (hg.differentiable (by simp) x⁻¹).hasDerivAt.comp x hu
    rw [iteratedDeriv_succ,ha.deriv_eq]
    erw [((hu.pow (k+2)).fun_mul hv).deriv]
    simp only [Function.comp_apply,Pi.pow_apply]
    push_cast
    ring

theorem kernel_decay (hb : 0 < b) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ ‖x‖ →
      ‖iteratedDeriv k (kernel b) x‖ * ‖x‖^(k+2) ≤ C := by
  obtain ⟨g,hg,he⟩ := reciprocal hb k
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  refine ⟨max C 0,le_max_right ..,fun x hx => ?_⟩
  have ht : 0 < ‖x‖ := zero_lt_one.trans_le hx
  have hm : x⁻¹ ∈ Icc (-1:ℝ) 1 := by
    rw [mem_Icc, ← abs_le,← Real.norm_eq_abs,norm_inv]
    exact inv_le_one_of_one_le₀ hx
  rw [he x (norm_pos_iff.mp ht),norm_mul,norm_pow,norm_inv,mul_comm _ ‖g _‖,
    mul_assoc,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ ht.ne'),mul_one]
  exact (hC _ hm).trans (le_max_left ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson

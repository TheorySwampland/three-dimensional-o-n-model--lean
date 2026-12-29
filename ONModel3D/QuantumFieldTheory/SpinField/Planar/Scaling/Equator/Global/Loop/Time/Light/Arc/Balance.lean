module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Arc.Identity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The zero and first modes of the two time orders

The signed integral selects the difference of the two limiting values.
The unweighted integral selects their sum. The only input on the
diameter is a first-order bound on the commutator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Arc

open Filter MeasureTheory Set Complex
open scoped Real Topology Interval

variable {f g : ℂ → ℂ} {r ε : ℝ}

private theorem compare (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hr : 0 < r) (h : ∀ x : ℝ, x ≠ 0 → |x| ≤ r → ‖f x - g x‖ ≤ ε) :
    ‖edge f r + edge g (-r)‖ ≤ ε*(2*r) := by
  have hi : Continuous (fun x : ℝ => f x) := hf.continuous.comp continuous_ofReal
  have hj : Continuous (fun x : ℝ => g x) := hg.continuous.comp continuous_ofReal
  rw [edge_eq hf,edge_eq hg,neg_neg,intervalIntegral.integral_symm r (-r),← sub_eq_add_neg,
    ← intervalIntegral.integral_sub (hi.intervalIntegrable _ _) (hj.intervalIntegrable _ _)]
  rw [show 2*r = |-r-r| by rw [abs_of_neg (by linarith only [hr])]; ring]
  apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
  filter_upwards [volume.ae_ne (0:ℝ)] with x hx
  intro hmem
  apply h x hx
  rw [uIoc_of_ge (by linarith only [hr] : -r ≤ r)] at hmem
  exact abs_le.mpr ⟨hmem.1.le,hmem.2⟩

theorem shift_mass (g : ℂ → ℂ) (r : ℝ) :
    mass (fun z => g (-z)) (-r) = mass g r := by
  simp [mass,circleMap_zero]

theorem shift_edge (g : ℂ → ℂ) (r : ℝ) :
    edge (fun z => g (-z)) (-r) = -edge g r := by
  simp [edge,circleMap_zero,intervalIntegral.integral_neg]

theorem edge_bound (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hr : 0 < r) (hε : 0 ≤ ε)
    (h : ∀ x : ℝ, |x| ≤ r → ‖f x - g (-(x:ℂ))‖ ≤ ε*|x|) :
    ‖edge f r - edge g r‖ ≤ ε*r*(2*r) := by
  have ht : Differentiable ℂ (fun z => g (-z)) := hg.comp differentiable_id.neg
  rw [sub_eq_add_neg,← shift_edge]
  exact compare hf ht hr fun x _ hx =>
    (h x hx).trans (mul_le_mul_of_nonneg_left hx hε)

theorem mass_bound (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hr : 0 < r) (h : ∀ x : ℝ, |x| ≤ r → ‖f x - g (-(x:ℂ))‖ ≤ ε*|x|) :
    ‖mass f r + mass g r - (2*π:ℂ)*f 0‖ ≤ ε*(2*r) := by
  have ht : Differentiable ℂ (fun z => g (-z)) := hg.comp differentiable_id.neg
  have h₀ : f 0 = g 0 := by
    have hi := h 0 (by simpa using hr.le)
    simpa [sub_eq_zero] using hi
  have hb := compare (regular hf) (regular ht) hr (ε := ε) (by
    intro x hx hs
    have hx' : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr hx
    rw [dslope_of_ne _ hx',dslope_of_ne _ hx',slope_def_field,slope_def_field,
      sub_zero,neg_zero,← sub_div,h₀,sub_sub_sub_cancel_right,norm_div,norm_real,Real.norm_eq_abs]
    exact (div_le_iff₀ (abs_pos.mpr hx)).mpr (h x hs))
  rw [edge_slope hf hr.ne',edge_slope ht (neg_ne_zero.mpr hr.ne'),shift_mass,neg_zero,← h₀,
    ← add_mul,norm_mul,norm_I,mul_one] at hb
  convert hb using 2
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Arc
end

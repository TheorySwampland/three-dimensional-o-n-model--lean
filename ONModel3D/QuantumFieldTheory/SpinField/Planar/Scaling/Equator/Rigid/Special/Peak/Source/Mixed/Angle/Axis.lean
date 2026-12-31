module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angle.Strip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angle.Positive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Remove the radial weight before interchanging the axes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angle

open Complex Filter Set
open scoped Classical Topology

variable {f : ℂ → ℂ} {z : ℂ} {y : ℝ}

theorem weight (y : ℝ) : 1+(I*(y:ℂ))^2 = ((1-y^2 : ℝ) : ℂ) := by
  rw [mul_pow,I_sq]
  push_cast
  ring

theorem weight_pos (hy : |y| < 1) : 0 < 1-y^2 := by
  have hh := abs_lt.mp hy
  nlinarith [mul_pos (sub_pos.mpr hh.2) (sub_pos.mpr hh.1)]

theorem Slice.axis (h : Slice f) (ha : LocalPositive (fun x => f x)) (hy : |y| < 1) :
    0 ≤ (normal f (I*y)).re ∧ (normal f (I*y)).im = 0 := by
  have ht := ha.diameter (h.analytic.mono disk_strip) hy
  have hz : I*(y:ℂ) ∈ strip := by simpa [strip] using hy
  rw [h.reflect hz,Complex.add_re] at ht
  rw [normal,weight,← ofReal_pow,Complex.mul_re,Complex.mul_im,
    ofReal_re,ofReal_im,h.imaginary hy]
  simp only [zero_mul,mul_zero,sub_zero,add_zero]
  exact ⟨mul_nonneg (pow_nonneg (weight_pos hy).le _) (by linarith),trivial⟩

theorem Slice.normal_analytic (h : Slice f) (hz : z ∈ strip) :
    AnalyticAt ℂ (normal f) z := by
  unfold normal
  exact ((analyticAt_const.add (analyticAt_id.pow 2)).pow 3).mul (h.analytic _ hz)

theorem Slice.normal_neg (h : Slice f) (hz : z ∈ strip) : normal f (-z) = normal f z := by
  rw [normal,normal,neg_sq,h.reflect hz]

theorem Slice.reciprocal_germ (h : Slice f) :
    normal f =ᶠ[𝓝 (1:ℂ)] fun z => normal f (-z⁻¹) := by
  have hp : ((1:ℝ):ℂ) ∈ strip := strip_real _
  have h₁ : -((1:ℝ):ℂ)⁻¹ ∈ strip := by simp [strip]
  have hh : AnalyticAt ℂ (fun z => normal f (-z⁻¹)) ((1:ℝ):ℂ) :=
    (h.normal_analytic h₁).comp (f := fun z : ℂ => -z⁻¹)
      (show AnalyticAt ℂ (fun z : ℂ => -z⁻¹) ((1:ℝ):ℂ) from
        (analyticAt_id.inv (by simp : id ((1:ℝ):ℂ) ≠ 0)).neg)
  rw [← Complex.ofReal_one]
  apply real_germ (h.normal_analytic hp) hh
  filter_upwards [lt_mem_nhds zero_lt_one] with x hx
  have hx' : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show 0 < x from hx).ne'
  have hz : (x:ℂ)⁻¹ ∈ strip := by simpa only [ofReal_inv] using strip_real x⁻¹
  rw [h.normal_neg hz,normal,normal,h.reciprocal x hx]
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angle
end

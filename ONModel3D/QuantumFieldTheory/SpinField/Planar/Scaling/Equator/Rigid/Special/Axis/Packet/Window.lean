module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet.Existence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The lower profile as a translated smooth compact real test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet

open Filter MeasureTheory Complex Set Spectral
open scoped ContDiff Topology

variable {g : ℝ → ℝ} {q : ℝ} {z : ℂ}

open Poisson (squeeze transform jet)

def shifted (q m s : ℝ) (f : ℝ → ℝ) (y : ℝ) :=
  Real.exp (q*s/2) * (Real.exp s)⁻¹ * f ((y-m)/Real.exp s)

theorem shifted_transform (q m s : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    transform (shifted q m s f) x =
      Complex.exp (I*m*x) * (Real.exp (q*s/2) • transform f (Real.exp s*x)) := by
  let F := fun y : ℝ => (shifted q m s f y:ℂ) * Complex.exp (I*x*y)
  have hn : (Real.exp s:ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have h := Measure.integral_comp_mul_left (fun y => F (m+y)) (Real.exp s)
  rw [integral_add_left_eq_self,abs_of_pos (by positivity),Complex.real_smul,ofReal_inv] at h
  change (∫ y, F y) = _
  rw [← mul_inv_cancel_left₀ hn (∫ y, F y),← h,← integral_const_mul,
    transform,Complex.real_smul,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  unfold F shifted
  rw [add_sub_cancel_left,mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
  simp only [ofReal_add,ofReal_mul,ofReal_inv]
  rw [show I * x * (m + (Real.exp s:ℂ)*y) = I*m*x + I*((Real.exp s:ℂ)*x)*y by ring,
    Complex.exp_add]
  field_simp

theorem shifted_smooth (q m s : ℝ) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (shifted q m s g) := by
  unfold shifted
  fun_prop

theorem shifted_support (q m s : ℝ) (g : ℝ → ℝ) :
    tsupport (shifted q m s g) ⊆ (fun y => m+Real.exp s*y) '' tsupport g := by
  have h : tsupport (shifted q m s g) ⊆
      (fun y => (y-m)/Real.exp s) ⁻¹' tsupport g := by
    apply closure_minimal _ ((isClosed_tsupport g).preimage (by fun_prop))
    intro y hy
    apply subset_tsupport
    intro he
    exact hy (by rw [shifted,he,mul_zero])
  intro y hy
  refine ⟨_,h hy,?_⟩
  change m + Real.exp s * ((y-m)/Real.exp s) = y
  rw [mul_div_cancel₀ _ (Real.exp_pos _).ne']
  ring

theorem shifted_compact (q m s : ℝ) (hc : HasCompactSupport g) :
    HasCompactSupport (shifted q m s g) :=
  (hc.isCompact.image (show Continuous (fun y => m+Real.exp s*y) by fun_prop)).of_isClosed_subset
    (isClosed_tsupport _) (shifted_support q m s g)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Thin.Faint.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Unit.Rectangle.Corner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! # The column in physical units

A rotated column in the zero-time layer approaches the segment of length
four with the limiting direction, uniformly in the shift of the frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Faint

open UniqueCFT.Entropy.Sweep
open Critical (Spacing)
open Recovery (location)
open QFTInfra.Foundation
open scoped ComplexConjugate

variable {ω : Circle × ℂ} {a : Spacing} {r w : ℝ} {x : Site}

/-- A point of the zero-time plane. -/
def plane (z : ℂ) : Point 2 := ![0,z.re,z.im]

theorem plane_sub (z u : ℂ) : plane (z - u) = plane z - plane u := by
  ext i
  fin_cases i <;> simp [plane]

theorem plane_norm (z : ℂ) : ‖plane z‖ ≤ ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  fin_cases i
  · change ‖(0:ℝ)‖ ≤ _
    rw [norm_zero]
    exact norm_nonneg _
  · exact Complex.abs_re_le_norm z
  exact Complex.abs_im_le_norm z

/-- End points of the limiting segment. -/
def low (c : Circle) : Point 2 := plane (conj (c:ℂ) * ((-2:ℝ) * Complex.I))
def high (c : Circle) : Point 2 := plane (conj (c:ℂ) * ((2:ℝ) * Complex.I))

theorem on_segment (c : Circle) (t : ℝ) :
    plane (conj (c:ℂ) * (t * Complex.I)) = point (low c) (high c) ((t+2)/4) := by
  ext i
  fin_cases i <;>
    simp [plane,point,low,high] <;> ring

theorem low_ne_high (c : Circle) : low c ≠ high c := by
  intro h
  have h₁ := congrFun h 1
  have h₂ := congrFun h 2
  have hn := Complex.normSq_eq_norm_sq (c:ℂ)
  rw [Circle.norm_coe,Complex.normSq_apply] at hn
  simp [low,high,plane] at h₁ h₂
  have h₃ : (c:ℂ).im = 0 := by linarith only [h₁]
  have h₄ : (c:ℂ).re = 0 := by linarith only [h₂]
  rw [h₃,h₄] at hn
  norm_num at hn

theorem near (hω : ω.2 ∈ cell) (h₀ : 0 < r) (ha : a.val = r⁻¹) (c : Circle)
    (hx : x 0 = 0) (hs : spot ω x ∈ Column w r) :
    ∃ y ∈ segment ℝ (low c) (high c),
      dist (location a x) y ≤ w + 2*‖(ω.1:ℂ) - c‖ + 2*a.val := by
  let Z := spot ω x
  let i : UniqueCFT.Entropy.Sweep.Site := ![x 1,x 2]
  let t := Z.im / r
  have ht : |t| ≤ 2 := by
    rw [abs_div,abs_of_pos h₀]
    exact (div_le_iff₀ h₀).mpr hs.2
  have ht' := abs_le.mp ht
  refine ⟨plane (conj (c:ℂ) * (t * Complex.I)),?_,?_⟩
  · rw [on_segment]
    exact point_mem ⟨by linarith only [ht'.1],by linarith only [ht'.2]⟩
  have hZ : Z = (ω.1:ℂ) * (embed i + ω.2) := rfl
  have hc : conj (ω.1:ℂ) * (ω.1:ℂ) = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,Circle.norm_coe]
    norm_num
  have he : embed i = conj (ω.1:ℂ) * Z - ω.2 := by
    rw [hZ,← mul_assoc,hc,one_mul,add_sub_cancel_right]
  have hl : location a x = plane ((a.val:ℂ) * embed i) := by
    ext k
    fin_cases k
    · simp [location,plane,hx]
    · simp [location,plane,i]
    simp [location,plane,i]
  have hr : (r:ℂ) ≠ 0 := by exact_mod_cast h₀.ne'
  have hd : (a.val:ℂ) * embed i - conj (c:ℂ) * (t * Complex.I) =
      conj (ω.1:ℂ) * ((Z.re/r : ℝ):ℂ) + conj ((ω.1:ℂ) - c) * (t * Complex.I) - a.val * ω.2 := by
    rw [he]
    have hz : (a.val:ℂ) * Z = ((Z.re/r : ℝ):ℂ) + t * Complex.I := by
      rw [ha]
      conv_lhs => rw [← Complex.re_add_im Z]
      unfold t
      push_cast
      field_simp
    calc
      _ = conj (ω.1:ℂ) * ((a.val:ℂ) * Z) - a.val * ω.2 - conj (c:ℂ) * (t * Complex.I) := by ring
      _ = _ := by rw [hz,map_sub]; ring
  rw [dist_eq_norm,hl,← plane_sub,hd]
  refine (plane_norm _).trans ?_
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_mul,RCLike.norm_conj,Circle.norm_coe,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_div,abs_of_pos h₀]
    exact (div_le_iff₀ h₀).mpr hs.1
  · rw [norm_mul,RCLike.norm_conj,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
      Real.norm_eq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg a.property.le,mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_le_two_of_mem_cell hω) a.property.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Faint
end

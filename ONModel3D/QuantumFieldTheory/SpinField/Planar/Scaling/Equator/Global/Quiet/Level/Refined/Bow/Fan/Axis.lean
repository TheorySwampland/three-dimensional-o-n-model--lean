module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Guide
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The envelope on the diameter is attained either at
the middle longitude or at both endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan

open Set Metric Real

def band (b u : ℝ) := Icc (b-u) (b+u)

theorem unit_half (b : ℝ) : unit (b+π) = -unit b := by
  apply Complex.ext <;> simp [unit,cos_add,sin_add]

theorem axis_score (θ d r k b v : ℝ) :
    score θ d r (k • unit b) v = size θ d r^2 - k^2 - offset θ d r^2 +
      2*offset θ d r*k*cos (v-b) := by
  rw [score_eq,norm_smul,unit_norm,mul_one,Real.norm_eq_abs,sq_abs,cos_sub]
  simp only [along,Complex.smul_re,Complex.smul_im,smul_eq_mul,unit]
  ring

theorem score_order {θ d r k b u v : ℝ} (h : Data θ d r) (hu : u ∈ Ioc 0 π)
    (hv : v ∈ band b u) (hk : 0 ≤ k) :
    score θ d r (k • unit b) (b+u) ≤ score θ d r (k • unit b) v ∧
    score θ d r (k • unit b) v ≤ score θ d r (k • unit b) b ∧
    score θ d r (-k • unit b) b ≤ score θ d r (-k • unit b) v ∧
    score θ d r (-k • unit b) v ≤ score θ d r (-k • unit b) (b+u) := by
  have hh := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (v-b)) hu.2
    (abs_le.mpr ⟨by linarith only [hv.1],by linarith only [hv.2]⟩)
  rw [cos_abs] at hh
  have hp := mul_nonneg (mul_pos two_pos h.offset_bounds.1).le hk
  simp only [axis_score,add_sub_cancel_left,sub_self,cos_zero]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [mul_le_mul_of_nonneg_left hh hp,
    mul_le_mul_of_nonneg_left (cos_le_one (v-b)) hp]

theorem ends_equal (θ d r k b u : ℝ) :
    score θ d r (k • unit b) (b-u) = score θ d r (k • unit b) (b+u) := by
  rw [axis_score,axis_score,show b-u-b = -u by ring,cos_neg,add_sub_cancel_left]

def front (θ d b u r : ℝ) := exit θ d (b+u) b r
def back (θ d b u r : ℝ) := exit θ d (b+u) (b+π) r

def convexChart (θ d b u : ℝ) := line b (front θ d b 0) (back θ d b u)
def concaveChart (θ d b u : ℝ) := line b (front θ d b u) (back θ d b 0)

variable {θ d r : ℝ}

theorem front_eq (h : Data θ d r) (b u : ℝ) :
    score θ d r (front θ d b u r • unit b) (b+u) = 0 := by
  change size θ d r ^ 2 - dist (point θ d (b+u) b r) (post θ d (b+u) r) ^ 2 = 0
  rw [h.ray,sub_self]

theorem back_eq (h : Data θ d r) (b u : ℝ) :
    score θ d r (-back θ d b u r • unit b) (b+u) = 0 := by
  have he : point θ d (b+u) (b+π) r = -back θ d b u r • unit b := by
    rw [point,unit_half,smul_neg,neg_smul]
    rfl
  rw [← he,score,power,h.ray,sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan
end

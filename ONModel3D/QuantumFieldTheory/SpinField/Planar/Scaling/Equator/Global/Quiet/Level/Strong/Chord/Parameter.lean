module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A family of true circles through two fixed points. In
stereographic coordinates their inequalities are linear in a
strictly increasing function of the signed spherical curvature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Chord

open Real Set Metric

variable {p u v x y : ℝ} {z : ℂ}

def small := Ioc (0:ℝ) (1/10000000000)
def angles := Icc (-12:ℝ) 12

def root (p u : ℝ) := √((4-p^2)^2 - 16*u^2*p^2)
def slope (p u : ℝ) := 2*u / root p u
def value (p u : ℝ) (z : ℂ) := slope p u * (p^2-‖z‖^2) - z.im

theorem short (hp : p ∈ small) : p ≤ 1/1000 := hp.2.trans (by norm_num)
theorem abs_le_twelve (hu : u ∈ angles) : |u| ≤ 12 := abs_le.mpr hu

theorem root_bounds (hp : p ∈ small) (hu : u ∈ angles) :
    root p u ∈ Icc (3:ℝ) 4 := by
  have hb := pow_le_pow_left₀ hp.1.le (short hp) 2
  have hc := pow_le_pow_left₀ (abs_nonneg _) (abs_le_twelve hu) 2
  rw [sq_abs] at hc
  have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 399/100)
    (show (399:ℝ)/100 ≤ 4-p^2 by linarith only [hb]) 2
  have h₂ := pow_le_pow_left₀ (by linarith only [hb] : 0 ≤ 4-p^2)
    (sub_le_self 4 (sq_nonneg p)) 2
  constructor
  · refine Real.le_sqrt_of_sq_le ?_
    linarith only [hb,h₁,mul_le_mul_of_nonneg_right hc (sq_nonneg p)]
  refine Real.sqrt_le_iff.mpr ⟨by norm_num,?_⟩
  linarith only [h₂,mul_nonneg (sq_nonneg u) (sq_nonneg p)]

theorem root_pos (hp : p ∈ small) (hu : u ∈ angles) : 0 < root p u :=
  (by norm_num : (0:ℝ) < 3).trans_le (root_bounds hp hu).1

theorem root_sq (hp : p ∈ small) (hu : u ∈ angles) :
    root p u ^ 2 = (4-p^2)^2 - 16*u^2*p^2 :=
  Real.sq_sqrt (Real.sqrt_pos.mp (root_pos hp hu)).le

theorem slope_le (hp : p ∈ small) (hu : u ∈ angles) : |slope p u| ≤ 8 := by
  rw [slope,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_pos (root_pos hp hu),
    div_le_iff₀ (root_pos hp hu)]
  linarith only [abs_le_twelve hu,(root_bounds hp hu).1]

theorem slope_neg (p u : ℝ) : slope p (-u) = -slope p u := by
  rw [slope,slope,show root p (-u) = root p u by simp only [root,neg_sq],mul_neg,neg_div]

theorem in_angles_neg (hu : u ∈ angles) : -u ∈ angles := by
  constructor <;> linarith only [hu.1,hu.2]

theorem slope_lower (hp : p ∈ small) (hu : u ∈ angles) (h : 0 ≤ u) :
    u/2 ≤ slope p u := by
  rw [slope,le_div_iff₀ (root_pos hp hu)]
  linarith only [mul_le_mul_of_nonneg_left (root_bounds hp hu).2 h]

private theorem increase_pos (hp : p ∈ small) (hv : v ∈ angles)
    (h : 0 ≤ u) (he : u ≤ v) :
    (v-u)/2 ≤ slope p v - slope p u := by
  have hr : root p v ≤ root p u :=
    sqrt_le_sqrt (sub_le_sub_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h he 2)
        (by norm_num)) (sq_nonneg p)) _)
  have hh : 2*u / root p u ≤ 2*u / root p v :=
    div_le_div_of_nonneg_left (by positivity) (root_pos hp hv) hr
  unfold slope
  refine le_trans ?_ (sub_le_sub_left hh _)
  rw [← sub_div,le_div_iff₀ (root_pos hp hv)]
  linarith only [mul_le_mul_of_nonneg_left (root_bounds hp hv).2 (sub_nonneg.mpr he)]

theorem increase (hp : p ∈ small) (hu : u ∈ angles) (hv : v ∈ angles) (he : u ≤ v) :
    (v-u)/2 ≤ slope p v - slope p u := by
  rcases le_total 0 u with h|h
  · exact increase_pos hp hv h he
  rcases le_total v 0 with h'|h'
  · have hh := increase_pos hp (in_angles_neg hu)
      (neg_nonneg.mpr h') (neg_le_neg he)
    rw [slope_neg,slope_neg] at hh
    linarith only [hh]
  have hh := slope_lower hp (in_angles_neg hu) (neg_nonneg.mpr h)
  rw [slope_neg] at hh
  linarith only [hh,slope_lower hp hv h']

theorem slope_mono (hp : p ∈ small) : MonotoneOn (slope p) angles :=
  fun _ hu _ hv he => by linarith only [he,increase hp hu hv he]

theorem slope_zero (p : ℝ) : slope p 0 = 0 := by simp [slope]

theorem value_zero (p : ℝ) (z : ℂ) : value p 0 z = -z.im := by simp [value,slope_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Chord
end

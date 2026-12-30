module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Latitude.Relation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform height estimates along a short latitude arc. The signed
first-order displacement is the imaginary coordinate of the local
direction times the latitude speed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Latitude

open Filter Metric Real Set
open Loop (patch)
open UniqueCFT.Entropy.Sweep (magnify)
open UniqueCFT.Entropy.Sweep.ArcLoop (orbit_re orbit_im orbit_norm)
open scoped Topology ComplexConjugate

variable {θ r s t h ε : ℝ} {z w : ℂ}

open Corner.Shape (angle radius)
open UniqueCFT.Entropy.Sweep (direction norm_mul_direction)

variable {q : ℝ}

variable {a b c : ℝ}

theorem product_bound (ha : |a| ≤ 1) (hb : |b| ≤ c) : |a*b| ≤ c := by
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans ((one_mul _).le.trans hb)

private theorem cos_bound (hs : |s| ≤ h) : |cos s - 1| ≤ h^2 := by
  have he := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at he
  rw [abs_of_nonpos (sub_nonpos.mpr (cos_le_one _))]
  linarith only [he,one_sub_sq_div_two_le_cos (x := s),sq_nonneg h]

private theorem sin_bound (hs : |s| ≤ h) (hh : h ≤ 1) : |sin s - s| ≤ h^2 := by
  rw [abs_sub_comm]
  refine (abs_sub_sin_le s).trans ?_
  have ht := pow_le_pow_left₀ (abs_nonneg _) hs 3
  linarith only [ht,mul_le_mul_of_nonneg_right hh (sq_nonneg h),sq_nonneg h]

theorem cosine_shift (r : ℝ) (hs : |s| ≤ h) (hh : h ≤ 1) :
    |cos (r-s) - (cos r + sin r*s)| ≤ 2*h^2 := by
  rw [cos_sub,show cos r*cos s + sin r*sin s - (cos r + sin r*s) =
    cos r*(cos s - 1) + sin r*(sin s-s) by ring,two_mul]
  exact (abs_add_le ..).trans (add_le_add
    (product_bound (abs_cos_le_one r) (cos_bound hs))
    (product_bound (abs_sin_le_one r) (sin_bound hs hh)))

theorem height_change (θ : ℝ) (z : ℂ) (hs : |s| ≤ h) :
    |height θ s z - height θ 0 z| ≤ 2*h := by
  have hc : |cos s - 1| ≤ h := by
    have he := abs_cos_sub_cos_le s 0
    rw [cos_zero,sub_zero] at he
    exact he.trans hs
  rw [height_eq θ s,add_sub_cancel_left,two_mul]
  refine product_bound (abs_sin_le_one _) ((abs_add_le ..).trans (add_le_add ?_ ?_))
  · rw [mul_comm]
    exact product_bound (along_le _) hc
  · rw [mul_comm]
    exact product_bound (across_le _) (abs_sin_le_abs.trans hs)

def velocity (θ : ℝ) (p : Circle) : ℝ := sin θ * (p:ℂ).im

theorem velocity_le (θ : ℝ) (p : Circle) : |velocity θ p| ≤ 1 :=
  product_bound (abs_sin_le_one _) ((Complex.abs_im_le_norm _).trans_eq (Circle.norm_coe _))

theorem near (ht : θ ∈ belt) (hn : 2+axis θ*z ≠ 0) (hs : |s| ≤ h) (hh : h ≤ 1) :
    let w := center (-axis θ) z
    |height θ s z - cos (angle w - velocity θ (direction w)*s)| ≤ 4*h^2 := by
  let w := center (-axis θ) z
  let v := velocity θ (direction w)
  let u := angle w
  have hv : |v| ≤ 1 := velocity_le _ _
  have h₀ := height_back ht hn s
  change height θ s z = cos u + sin θ * ((cos s-1)*along z) + sin u*v*sin s at h₀
  have ha : |height θ s z - (cos u + sin u * (v*s))| ≤ 2*h^2 := by
    rw [show height θ s z - (cos u + sin u * (v*s)) =
      sin θ * (along z * (cos s-1)) + sin u * (v * (sin s-s)) by rw [h₀]; ring,two_mul]
    exact (abs_add_le ..).trans (add_le_add
      (product_bound (abs_sin_le_one _) (product_bound (along_le _) (cos_bound hs)))
      (product_bound (abs_sin_le_one _) (product_bound hv (sin_bound hs hh))))
  have hb := cosine_shift u (product_bound hv hs) hh
  change |height θ s z - cos (u-v*s)| ≤ 4*h^2
  rw [show (4:ℝ)*h^2 = 2*h^2 + 2*h^2 by ring]
  exact (abs_sub_le _ (cos u+sin u*(v*s)) _).trans
    (add_le_add ha ((abs_sub_comm ..).le.trans hb))

theorem tube_regular (ht : θ ∈ belt) (hr : r ∈ widths) (hh : h ≤ 1/10)
    (hz : z ∈ tube θ r h) : 2 + axis θ*z ≠ 0 := by
  obtain ⟨s,hs,hz⟩ := (mem_tube ht hr).mp hz
  have hd := (abs_le.mp (height_change θ z (show |s| ≤ h by rw [abs_of_nonneg hs.1]; exact hs.2))).2
  have hl := pow_le_pow_left₀ (widths_pos hr).le hr.2.le 2
  exact pole ht (by linarith only [hd,hh,hz,hl,one_sub_sq_div_two_le_cos (x := r)])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Latitude

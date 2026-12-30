module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Orbit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual planar arc in the latitude table is a union of caps.
A point belongs to the cap with centre angle s when its spherical
height along that direction exceeds the cosine of the cap radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Latitude

open Filter Metric Real Set
open Loop (patch)
open UniqueCFT.Entropy.Sweep (magnify)
open UniqueCFT.Entropy.Sweep.ArcLoop (orbit_re orbit_im orbit_norm)
open scoped Topology ComplexConjugate

variable {θ r s t h ε : ℝ} {z w : ℂ}

open UniqueCFT.Entropy.Sweep.ArcLoop (mem)

def belt := Ioo (π/2-1/50) (π/2+1/50)
def widths := Ioo (49/100:ℝ) (52/100)

/-- The tube is read in the same units as the source. -/
def tube (θ r h : ℝ) : Set ℂ :=
  magnify (Level.orbit (θ,r)) (Physical.arc 0 h (Loop.Ratio.radius (θ,r)))

def height (θ s : ℝ) (z : ℂ) : ℝ :=
  ((4-‖z‖^2)*cos θ + 4*sin θ*(cos s*z.re + sin s*z.im)) / (4+‖z‖^2)

theorem sin_pos_belt (ht : θ ∈ belt) : 0 < sin θ := by
  obtain ⟨ha,hb⟩ := ht
  exact sin_pos_of_pos_of_lt_pi (by linarith only [ha,pi_gt_three]) (by linarith only [hb,pi_gt_three])

theorem cos_lower (ht : θ ∈ belt) : -(1/50) ≤ cos θ := by
  obtain ⟨ha,hb⟩ := ht
  have h := (abs_le.mp (abs_sin_le_abs (x := π/2-θ))).1
  rw [sin_pi_div_two_sub] at h
  exact (neg_le_neg (abs_le.mpr ⟨by linarith only [hb],by linarith only [ha]⟩)).trans h

theorem widths_pos (hr : r ∈ widths) : 0 < r := by linarith only [hr.1]

theorem widths_sin (hr : r ∈ widths) : 0 < sin r :=
  sin_pos_of_pos_of_lt_pi (widths_pos hr) (by linarith only [hr.2,pi_gt_three])

theorem sum_pos (ht : θ ∈ belt) (hr : r ∈ widths) : 0 < cos r + cos θ := by
  have hh := pow_le_pow_left₀ (widths_pos hr).le hr.2.le 2
  linarith only [hh,cos_lower ht,one_sub_sq_div_two_le_cos (x := r)]

theorem width_scale (ht : θ ∈ belt) (hr : r ∈ widths) :
    Level.orbit (θ,r)*Physical.thickness (Loop.Ratio.radius (θ,r)) =
      2*sin r / (cos r + cos θ) := by
  have hs := sin_pos_belt ht
  have hr' := widths_sin hr
  have hh := sum_pos ht hr
  change 2*sin θ / (cos r + cos θ) * (1 / (sin θ/sin r - 1 + 1)) = _
  rw [sub_add_cancel]
  field_simp

private theorem squares (ht : θ ∈ belt) (hr : r ∈ widths) (z : ℂ) (s : ℝ) :
    (cos r+cos θ) * (dist z (UniqueCFT.Entropy.Sweep.ArcLoop.orbit (Level.orbit (θ,r)) s)^2 -
      (2*sin r / (cos r + cos θ))^2) =
      (4+‖z‖^2)*cos r - ((4-‖z‖^2)*cos θ + 4*sin θ*(cos s*z.re + sin s*z.im)) := by
  have hp := orbit_pos (z := (θ,r)) ⟨ht,hr⟩
  have hh := sum_pos ht hr
  rw [Complex.dist_eq,Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,orbit_norm hp,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    orbit_re,orbit_im]
  have he : Level.orbit (θ,r) = 2*sin θ / (cos r + cos θ) := rfl
  rw [he]
  field_simp
  linarith only [sin_sq_add_cos_sq θ,sin_sq_add_cos_sq r]

theorem mem_tube (ht : θ ∈ belt) (hr : r ∈ widths) :
    z ∈ tube θ r h ↔ ∃ s ∈ Icc 0 h, cos r < height θ s z := by
  have hp := orbit_pos (z := (θ,r)) ⟨ht,hr⟩
  rw [tube,Physical.arc,Physical.arc_scale hp,mul_one,width_scale ht hr,mem]
  refine exists_congr fun s => and_congr_right fun _ => ?_
  have hd := sum_pos ht hr
  have hn := div_pos (mul_pos two_pos (widths_sin hr)) hd
  rw [← sq_lt_sq₀ dist_nonneg hn.le,← sub_neg,← mul_lt_mul_iff_right₀ hd,mul_zero,squares ht hr,
    sub_neg,height,lt_div_iff₀' (by positivity)]

theorem tube_mono (ht : θ ∈ belt) (hr : r ∈ widths) (hs : s ∈ widths) (h : r ≤ s) :
    tube θ r t ⊆ tube θ s t := by
  intro z hz
  obtain ⟨u,hu,hz⟩ := (mem_tube ht hr).mp hz
  exact (mem_tube ht hs).mpr ⟨u,hu,(cos_le_cos_of_nonneg_of_le_pi (widths_pos hr).le
    (by linarith only [hs.2,pi_gt_three]) h).trans_lt hz⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Latitude

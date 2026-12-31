module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Pencil.Circle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two points of the common chord and their separation in the physical plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil

open Real Set Metric Biarc Filter
open Latitude (widths belt)
open scoped Pointwise RealInnerProductSpace Topology

variable {a r u θ s b v d : ℝ} {w z : ℂ} {x : Space}

def land (u v t : ℝ) : ℂ := ⟨2*v/(1+u),2*t/(1+u)⟩

theorem landed {t : ℝ} (hp : 0 < 1+u) (he : u^2+v^2+t^2 = 1) :
    stereo (land u v t) 0 = u ∧ stereo (land u v t) 1 = v ∧ stereo (land u v t) 2 = t := by
  have hn : 4 + ‖land u v t‖^2 = 8/(1+u) := by
    rw [Complex.sq_norm,Complex.normSq_apply,land]
    change 4+(2*v/(1+u)*(2*v/(1+u))+2*t/(1+u)*(2*t/(1+u))) = _
    field_simp
    linarith only [he]
  rw [stereo_zero,stereo_one,stereo_two,hn,show 4-‖land u v t‖^2 = 8-8/(1+u)
    by linarith only [hn]]
  simp only [land]
  constructor
  · field_simp
    ring
  constructor <;> field_simp <;> ring

def contact (a r : ℝ) (e : ℝ) := land (level a*cos r) (e*a) (level a*sin r)

theorem common_line (ha : Small a) (hr : r ∈ widths) {e : ℝ} (he : e^2 = 1) :
    radial r (stereo (contact a r e)) = level a ∧ inward r (stereo (contact a r e)) = 0 := by
  have hc : 0 < 1+level a*cos r :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (sqrt_nonneg _)
      (by linarith only [(band hr).cos_range.1]))
  have hs : (level a*cos r)^2+(e*a)^2+(level a*sin r)^2 = 1 := by
    rw [mul_pow,mul_pow,mul_pow,he]
    linear_combination level a^2 * sin_sq_add_cos_sq r + ha.level_sq

  obtain ⟨h₁,_,h₂⟩ := landed hc hs
  rw [radial,inward,contact,h₁,h₂]
  constructor
  · linear_combination level a * sin_sq_add_cos_sq r
  ring

theorem on_sphere (d : Plane a r u) {e : ℝ} (he : e^2 = 1) :
    contact a r e ∈ sphere (center a r u) (size a r u) := by
  let x := stereo (contact a r e)
  have h := common_line d.small d.radius he
  have h₀ : axis a r u*x 0 + tilt a r u*x 2 - floorAt a u = 0 := by
    rw [axis,tilt,floorAt]
    change radial r x = _ ∧ inward r x = _ at h
    unfold radial inward at h
    linear_combination cos u*h.1 + depth a u*h.2
  have hh := on_plane (w := contact a r e) d.den_pos d.unit
  rw [h₀,zero_mul] at hh
  rw [mem_sphere,← sq_eq_sq₀ dist_nonneg
    (show 0 ≤ size a r u by linarith only [d.size_range.1])]
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left d.den_pos.ne')).symm

theorem chord (ha : Small a) (hr : r ∈ widths) :
    dist (contact a r 1) (contact a r (-1)) ∈ Icc (2*a) (4*a) := by
  let D := 1+level a*cos r
  have hm : 0 ≤ level a*cos r :=
    mul_nonneg (sqrt_nonneg _) (by linarith only [(band hr).cos_range.1])
  have h₀ : 1 ≤ D := le_add_of_nonneg_right hm
  have h₁ : D ≤ 2 := by
    unfold D
    linarith only [mul_le_of_le_one_left
      (show 0 ≤ cos r by linarith only [(band hr).cos_range.1]) ha.level_bounds.2,cos_le_one r]
  have hd : 0 < D := zero_lt_one.trans_le h₀
  have he : contact a r 1 - contact a r (-1) = ((4*a/D:ℝ):ℂ) := by
    apply Complex.ext <;> simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,contact,land,D] <;> ring
  rw [dist_eq_norm,he,Complex.norm_real,Real.norm_of_nonneg
    (div_nonneg (mul_nonneg (by norm_num) ha.1.le) hd.le),mem_Icc,le_div_iff₀ hd,div_le_iff₀ hd]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left h₀ ha.1.le,
    mul_le_mul_of_nonneg_left h₁ ha.1.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Pencil.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Pencil.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Aim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Chord.Stereo
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform control of the stereographic coordinates along a moving latitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil

open Real Set Metric Biarc Filter
open Latitude (widths belt)
open scoped Pointwise RealInnerProductSpace Topology

variable {a r u θ s b v d : ℝ} {w z : ℂ} {x : Space}

open Congruence (Aim)

theorem orbit_range (ht : θ ∈ belt) (hr : r ∈ widths) :
    orbit (θ,r) ∈ Icc (21/10) (24/10) := by
  have h := Latitude.sum_pos ht hr
  change 2 * sin θ/(cos r + cos θ) ∈ _
  rw [mem_Icc,le_div_iff₀ h,div_le_iff₀ h]
  constructor <;> linarith only [Aim.sin_lower ht,sin_le_one θ,Aim.cos_width hr,
    (band hr).cos_range.2,abs_le.mp (Aim.cos_bound ht)]

theorem orbit_change (ht : θ ∈ belt) (hr : r ∈ widths) (hs : s ∈ widths) (he : r < s) :
    |orbit (θ,s)-orbit (θ,r)| ≤ 153/100*(s-r) := by
  have hd := Latitude.sum_pos ht hr
  have hl := Latitude.sum_pos ht hs
  have hi : orbit (θ,s) - orbit (θ,r) = orbit (θ,r) * (cos r - cos s) / (cos s + cos θ) := by
    change 2*sin θ/(cos s+cos θ) - 2*sin θ/(cos r+cos θ) =
      2*sin θ/(cos r+cos θ)*(cos r - cos s)/(cos s+cos θ)
    field_simp
    ring
  have hu := cosine_difference (band hr) (band hs) he
  have hv := orbit_pos (z := (θ,r)) ⟨ht,hr⟩
  have hy : 0 ≤ cos r - cos s := by linarith only [hu.1,he]
  rw [hi,abs_of_nonneg (div_nonneg (mul_nonneg hv.le hy) hl.le),div_le_iff₀ hl]
  have hc : 84/100 ≤ cos s + cos θ := by
    linarith only [Aim.cos_width hs,(abs_le.mp (Aim.cos_bound ht)).1]
  linarith only [mul_le_mul (orbit_range ht hr).2 hu.2 hy (by norm_num),
    mul_le_mul_of_nonneg_left hc (sub_pos.mpr he).le,he]

theorem confined (d : Plane a r u) (hw : w ∈ cap a r u) : ‖w‖ < 59/100 := by
  rw [d.disk] at hw
  have h := dist_triangle w (center a r u) 0
  rw [dist_zero_right,dist_zero_right] at h
  linarith only [h,mem_ball.mp hw,d.size_range.2,d.center_bound]

theorem contained (d : Plane a r u) (ht : θ ∈ belt) (hz : orbit (θ,r) • z ∈ cap a r u) :
    ‖z‖ < 281/1000 := by
  have h := confined d hz
  rw [norm_smul,Real.norm_of_nonneg (orbit_pos (z := (θ,r)) ⟨ht,d.radius⟩).le] at h
  linarith only [h,mul_le_mul_of_nonneg_right (orbit_range ht d.radius).1 (norm_nonneg z)]

theorem placed {F : ℝ → ℝ → Set ℂ} (ht : θ ∈ belt) (hr : r ∈ widths) :
    z ∈ V F a (θ,r) ↔ orbit (θ,r) • z ∈ F a r := by
  have ho := orbit_pos (z := (θ,r)) ⟨ht,hr⟩
  change (∃ w ∈ F a r, (orbit (θ,r))⁻¹ • w = z) ↔ _
  constructor
  · rintro ⟨_,hw,rfl⟩
    rwa [smul_inv_smul₀ ho.ne']
  exact fun h => ⟨_,h,inv_smul_smul₀ ho.ne' z⟩

theorem physical_change (ht : θ ∈ belt) (hr : r ∈ widths) (hs : s ∈ widths)
    (he : r < s) (hz : ‖z‖ ≤ 281/1000) :
    ‖stereo (orbit (θ,s) • z) - stereo (orbit (θ,r) • z)‖ ≤ 43/100*(s-r) := by
  apply (Strong.Chord.contract ..).trans
  rw [← sub_smul,norm_smul,Real.norm_eq_abs]
  linarith only [mul_le_mul (orbit_change ht hr hs he) hz (norm_nonneg z)
    (by linarith only [he]),he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil
end

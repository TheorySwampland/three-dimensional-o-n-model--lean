module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Pencil.Location
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A strict radial advance persists after including the change of chart scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil

open Real Set Metric Biarc Filter
open Latitude (widths belt)
open scoped Pointwise RealInnerProductSpace Topology

variable {a r u θ s b v d : ℝ} {w z : ℂ} {x : Space}

def mark (a r u : ℝ) (x : Space) :=
  axis a r u*x 0 + tilt a r u*x 2 - floorAt a u

theorem mem_mark (d : Plane a r u) : w ∈ cap a r u ↔ 0 < mark a r u (stereo w) := by
  rw [membership d.small d.angle,mark,sub_pos]

theorem mark_continuous (a r u : ℝ) : Continuous (fun w => mark a r u (stereo w)) := by
  have hs := stereo_continuous
  unfold mark
  fun_prop

theorem mark_growth (p : Plane a r u) (q : Plane a s v) (he : u-r = v-s)
    (hr : r < s) (hx : ‖x‖ = 1) :
    mark a r u x + 439/1000*(s-r) ≤ mark a s v x := by
  obtain ⟨h₁,h₂,h₃⟩ := variation p q he hr
  have hw (i : Fin 3) : |x i| ≤ 1 := (component x i).trans_eq hx
  have h₄ := mul_le_mul h₁ (hw 0) (abs_nonneg _) (by linarith only [hr])
  have h₅ := mul_le_mul h₂ (hw 2) (abs_nonneg _) (by linarith only [hr])
  rw [← abs_mul] at h₄ h₅
  unfold mark
  linarith only [(abs_le.mp h₄).2,(abs_le.mp h₅).2,h₃,hr]

theorem mark_move (p : Plane a r u) (x y : Space) :
    mark a r u x - mark a r u y ≤ (101/100)*‖x-y‖ := by
  have hx (i : Fin 3) : |x i-y i| ≤ ‖x-y‖ := component (x-y) i
  have h₁ := mul_le_mul (p.axis_range.2) (hx 0) (abs_nonneg _)
    (by linarith only [p.axis_range.1])
  have h₂ := mul_le_mul p.tilt_bound (hx 2) (abs_nonneg _) (by norm_num)
  rw [← abs_of_nonneg (by linarith only [p.axis_range.1] : 0 ≤ axis a r u),← abs_mul] at h₁
  rw [← abs_mul] at h₂
  unfold mark
  linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).2,norm_nonneg (x-y)]

theorem spread (p : Plane a r u) (q : Plane a s v) (he : u-r = v-s)
    (hr : r < s) (ht : θ ∈ belt) :
    closure {z : ℂ | orbit (θ,r) • z ∈ cap a r u} ⊆
      {z : ℂ | orbit (θ,s) • z ∈ cap a s v} := by
  let M (t j : ℝ) (w : ℂ) := mark a t j (stereo (orbit (θ,t) • w))
  have hm : Continuous (M r u) :=
    (mark_continuous a r u).comp (continuous_const_smul (orbit (θ,r)))
  have h : closure {z : ℂ | orbit (θ,r) • z ∈ cap a r u} ⊆
      {z : ℂ | 0 ≤ M r u z} ∩ {z | ‖z‖ ≤ 281/1000} :=
    closure_minimal (fun _ hx => ⟨((mem_mark p).mp hx).le,(contained p ht hx).le⟩)
      ((isClosed_le continuous_const hm).inter (isClosed_le continuous_norm continuous_const))
  intro z hz
  have hx : 0 ≤ M r u z := (h hz).1
  have hd := physical_change ht p.radius q.radius hr (h hz).2
  rw [norm_sub_rev] at hd
  have hn := (mark_move q _ _).trans (mul_le_mul_of_nonneg_left hd (by norm_num))
  apply (mem_mark q).mpr
  unfold M at hx
  linarith only [mark_growth p q he hr (stereo_unit (orbit (θ,r) • z)),hn,hx,hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil
end

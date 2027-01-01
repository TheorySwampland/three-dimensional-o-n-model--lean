module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Reading.Phase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! In the actual latitude the centers have unit planar radius, and the
radius of each disk is exactly the physical thickness. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port

open Metric Set Real Filter
open Latitude (belt widths)
open Loop.Ratio (radius)
open Bow.Fan (unit unit_norm)
open Physical (thickness)
open scoped Topology

variable {θ r s t u w κ : ℝ} {z : ℂ}

namespace Arc

open Congruence (Aim)

theorem center (ht : θ ∈ belt) (hr : r ∈ widths) : Bow.Fan.offset θ θ r = 1 := by
  have hp := Latitude.sin_pos_belt ht
  have hh := Latitude.sum_pos ht hr
  rw [Bow.Fan.offset,Bow.Fan.scale]
  field_simp

theorem width (ht : θ ∈ belt) (hr : r ∈ widths) :
    Bow.Fan.size θ θ r = thickness (radius (θ,r)) := by
  have hp := Latitude.sin_pos_belt ht
  have hh := Latitude.sum_pos ht hr
  have hs := Latitude.widths_sin hr
  change (cos r+cos θ)/(sin θ*(cos r+cos θ))*sin r = 1/(sin θ/sin r-1+1)
  rw [sub_add_cancel]
  field_simp

theorem cap (ht : θ ∈ belt) (hr : r ∈ widths) (s : ℝ) :
    Bow.cap (θ,r) θ s = ball (unit s) (thickness (radius (θ,r))) := by
  have hs : (Aim.mark θ s).Safe := Aim.mark_safe ht (Set.mem_insert ..)
  have he : (Aim.mark θ s).w = sin θ • unit s := by
    apply Complex.ext <;> simp only [Aim.mark,Bow.Fan.unit,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  rw [← Aim.mark_cut,Aim.cut_eq hs ht hr,he,← mul_smul]
  change ball (Bow.Fan.offset θ θ r • unit s) (Bow.Fan.size θ θ r) = _
  rw [center ht hr,one_smul,width ht hr]

theorem upper (ht : θ ∈ belt) (hr : r ∈ widths) (s t : ℝ) :
    Bow.upper (θ,r) θ s t = Physical.arc s t (radius (θ,r)) := by
  have h (u : ℝ) : UniqueCFT.Entropy.Sweep.ArcLoop.orbit 1 u = unit u := by
    apply Complex.ext
    · rw [UniqueCFT.Entropy.Sweep.ArcLoop.orbit_re,one_mul]
      rfl
    rw [UniqueCFT.Entropy.Sweep.ArcLoop.orbit_im,one_mul]
    rfl
  ext z
  change (∃ u ∈ Icc s t, z ∈ Bow.cap (θ,r) θ u) ↔ _
  simp only [Physical.arc,UniqueCFT.Entropy.Sweep.ArcLoop.mem,h,cap ht hr,mem_ball]

theorem region (ht : θ ∈ belt) (hr : r ∈ widths) (s w : ℝ) :
    Bow.upper (θ,r) θ s (s+w) =
      Reading.roll s (Physical.arc 0 w (radius (θ,r))) := by
  rw [Reading.roll_arc,zero_add,add_comm w s,upper ht hr]

end Arc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port
end

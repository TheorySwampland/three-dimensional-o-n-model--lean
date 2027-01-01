module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Unit.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Gain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Control the shifted logarithmic height in units frozen at the sensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window scalePrice)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {B ρ L m K : ℝ}
    {c x : Point 2} {ω g : Point 2 → ℝ}


theorem depth_one (x : Point 2) : 1 ≤ depth x :=
  le_add_of_nonneg_right (norm_nonneg _)

theorem depth_pos (x : Point 2) : 0 < depth x :=
  zero_lt_one.trans_le (depth_one x)

def contour (L : ℝ) (p : Point 2) := 1 + radius p^2 / (4*L^2)

theorem contour_one (L : ℝ) (p : Point 2) : 1 ≤ contour L p :=
  le_add_of_nonneg_right (by positivity)

theorem contour_upper (h : 1 ≤ L) (p : Point 2) : contour L p ≤ depth p^2 := by
  have hp := Source.Motion.quadratic_norm p
  unfold Source.quadratic at hp
  rw [contour,depth,div_mul_eq_div_div]
  have hk := div_le_self (by positivity : 0 ≤ radius p^2/4) (one_le_pow₀ h (n := 2))
  linarith only [hp,hk,norm_nonneg p]

theorem contour_lower (h : 1 ≤ L) (p : Point 2) : depth p^2 ≤ 8*L^2*contour L p := by
  have hl := zero_lt_one.trans_le h
  have he : 8*L^2*contour L p = 8*L^2 + 2*radius p^2 := by
    rw [contour,mul_add,mul_one]
    field_simp
    ring
  rw [he,depth]
  linarith only [pow_le_pow_left₀ (norm_nonneg p) (show ‖p‖ ≤ radius p from Collision.norm_le_radius p) 2,
    sq_nonneg (‖p‖-1),one_le_pow₀ h (n := 2)]

namespace Shape

theorem local_height (s : Shape B ρ L c ω) (hb : 0 < B) (z : Point 2) :
    |Unit.lengths B ω z - (-log ρ + log (contour L (z-c)))| ≤ 1 := by
  have ht := s.height (B • z)
  rw [level,inv_smul_smul₀ hb.ne'] at ht
  convert ht using 2
  unfold Unit.lengths contour
  ring

variable (s : Shape B ρ L c ω) (r : Range B ρ L c x m)
include s r

theorem length_bound (z : Point 2) :
    -1-log ρ ≤ Unit.lengths B ω z ∧
      |Unit.lengths B ω z| ≤ 1-log ρ+2*log (depth (z-c)) := by
  have hi := abs_le.mp (s.local_height r.positive z)
  have he := log_nonpos r.unit.1.le r.unit.2
  have ht := log_nonneg (depth_one (z-c))
  have hm := log_nonneg (contour_one L (z-c))
  have hu := log_le_log (zero_lt_one.trans_le (contour_one L (z-c)))
    (contour_upper r.size (z-c))
  rw [log_pow,Nat.cast_ofNat] at hu
  exact ⟨by linarith only [hi.1,hm],abs_le.mpr
    ⟨by linarith only [he,ht,hm,hi.1],by linarith only [hi.2,hu]⟩⟩

theorem oscillation (y z : Point 2) (hd : dist y z ≤ 1) :
    |Unit.lengths B ω y - Unit.lengths B ω z| ≤ 10 * dist y z^(1/8:ℝ) := by
  have hp := r.positive
  have he : dist (B • y) (B • z) = B * dist y z := by
    rw [dist_eq_norm,← smul_sub,norm_smul,dist_eq_norm,Real.norm_eq_abs,abs_of_pos hp]
  have ht := s.smooth _ _ (he.le.trans (mul_le_of_le_one_right hp.le hd))
  rw [he,mul_div_cancel_left₀ _ hp.ne'] at ht
  rwa [Unit.lengths,Unit.lengths,sub_sub_sub_cancel_right]

end Shape

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

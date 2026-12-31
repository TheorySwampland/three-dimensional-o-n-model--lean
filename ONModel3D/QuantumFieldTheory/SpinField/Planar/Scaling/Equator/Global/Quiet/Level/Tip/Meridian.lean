module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Latitude.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Front
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Coordinates at a moving contact. The orientation is chosen so that
the positive tangent points towards decreasing longitude at either
end of the semicircle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip

open Matrix Real Biarc
open scoped RealInnerProductSpace

def east (s : ℝ) (y : Space) := cos s * y 1 + sin s * y 2
def northward (s : ℝ) (y : Space) := cos s * y 2 - sin s * y 1
def altitude (θ s : ℝ) (y : Space) := cos θ * y 0 + sin θ * east s y

variable {e : ℝ} (he : e^2 = 1) (φ θ r s t : ℝ) (y : Space)

theorem east_add : east (s+t) y = cos t * east s y + sin t * northward s y := by
  unfold east northward
  rw [cos_add,sin_add]
  ring

theorem east_unit (hy : ‖y‖ = 1) : y 0 ^ 2 + east s y ^ 2 + northward s y ^ 2 = 1 := by
  have h := real_inner_self_eq_norm_sq y
  rw [hy,dot,vec3_dotProduct] at h
  change y 0*y 0+y 1*y 1+y 2*y 2 = (1:ℝ)^2 at h
  unfold east northward
  linear_combination h + (y 1^2+y 2^2) * sin_sq_add_cos_sq s

def meridianFrame : Frame where
  base := triple (cos φ) (sin φ) 0
  normal := triple (-e*sin φ) (e*cos φ) 0
  hand := e
  bb := by
    rw [dot,vec3_dotProduct]
    simp only [triple_zero,triple_one,triple_two]
    linear_combination sin_sq_add_cos_sq φ
  nn := by
    rw [dot,vec3_dotProduct]
    simp only [triple_zero,triple_one,triple_two]
    linear_combination e^2 * sin_sq_add_cos_sq φ + he
  bn := by
    rw [dot,vec3_dotProduct]
    simp only [triple_zero,triple_one,triple_two]
    ring
  hh := he

def seamFrame := (Turn.longitude (cos s) (sin s) (cos_sq_add_sin_sq s)).frame
  (meridianFrame he φ)

theorem seam_base : (seamFrame he φ s).base 0 = cos φ := rfl

theorem seam_dot : ⟪(seamFrame he φ s).base,y⟫ = altitude φ s y := by
  rw [dot,vec3_dotProduct]
  simp only [seamFrame,Turn.frame,Turn.longitude,meridianFrame,triple_zero,triple_one,
    triple_two,altitude,east]
  ring

theorem seam_normal :
    ⟪(seamFrame he φ s).normal,y⟫ = e * (cos φ * east s y - sin φ * y 0) := by
  rw [dot,vec3_dotProduct]
  simp only [seamFrame,Turn.frame,Turn.longitude,meridianFrame,triple_zero,triple_one,
    triple_two,east]
  ring

theorem seam_tangent : ⟪(seamFrame he φ s).tangent,y⟫ = -northward s y := by
  have hs : skew (meridianFrame he φ).normal (meridianFrame he φ).base = triple 0 0 (-e) := by
    apply space_ext <;> simp only [skew_zero,skew_one,skew_two,meridianFrame,triple_zero,
      triple_one,triple_two] <;> first | ring1 | linear_combination -e * sin_sq_add_cos_sq φ
  rw [Frame.tangent,real_inner_smul_left]
  unfold seamFrame
  simp only [Turn.frame,Turn.oriented,hs]
  rw [dot,vec3_dotProduct]
  simp only [Turn.longitude,meridianFrame,triple_zero,triple_one,triple_two,northward]
  linear_combination (sin s*y 1-cos s*y 2) * he

def bend (t : ℝ) := -cos t / sin t

theorem seam_left (hp : sin φ ≠ 0) :
    (seamFrame he φ s).score (e*bend φ) y = e*(y 0 - cos φ)/sin φ := by
  rw [Frame.score_eq,seam_dot,seam_normal,bend,altitude]
  field_simp
  linear_combination e * y 0 * sin_sq_add_cos_sq φ

include he in
theorem signed_sin : sin (e*r) = e*sin r := by
  rcases sq_eq_one_iff.mp he with h|h <;> simp [h]

include he in
theorem signed_cos : cos (e*r) = cos r := by
  rcases sq_eq_one_iff.mp he with h|h <;> simp [h]

theorem seam_right (hp : sin r ≠ 0) :
    (seamFrame he (θ+e*r) s).score (bend r) y = (altitude θ s y - cos r)/sin r := by
  rw [Frame.score_eq,seam_dot,seam_normal,bend,altitude,altitude,cos_add,sin_add,
    signed_sin he,signed_cos he]
  field_simp
  linear_combination (cos θ * y 0 + sin θ * east s y) * sin_sq_add_cos_sq r +
    ((cos θ * y 0 + sin θ * east s y) * sin r^2) * he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip
end

/-! Uniform separation of the two curvatures across the full latitude
patch. Each contact lies inside the visible part of the chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip

open Real Set Biarc
open Refined.Latitude (belt widths widths_pos)

variable {θ r φ e : ℝ}

def bends (e θ r : ℝ) : ℝ × ℝ := (e*bend (θ+e*r),bend r)

theorem belt_bounds (ht : θ ∈ belt) :
    |cos θ| ≤ 1/50 ∧ 9/10 ≤ sin θ := by
  have h := abs_le.mpr (show -(1/50:ℝ) ≤ π/2-θ ∧ π/2-θ ≤ 1/50 from
    ⟨by linarith only [ht.2],by linarith only [ht.1]⟩)
  have hc := (abs_sin_le_abs (x := π/2-θ)).trans h
  rw [sin_pi_div_two_sub] at hc
  have hs := one_sub_sq_div_two_le_cos (x := π/2-θ)
  rw [cos_pi_div_two_sub] at hs
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hh
  exact ⟨hc,by linarith only [hh,hs]⟩

theorem radius_bounds (hr : r ∈ widths) :
    2/5 ≤ sin r ∧ sin r ≤ 52/100 ∧ 4/5 ≤ cos r := by
  have hp := (widths_pos hr).le
  exact ⟨by linarith only [hr.1,pow_le_pow_left₀ hp hr.2.le 3,sin_ge_sub_cube hp],
    (sin_le hp).trans hr.2.le,
    by linarith only [one_sub_sq_div_two_le_cos (x := r),pow_le_pow_left₀ hp hr.2.le 2]⟩

theorem seam_bounds (he : e^2 = 1) (ht : θ ∈ belt) (hr : r ∈ widths) :
    |cos (θ+e*r)| ≤ 3/5 ∧ 4/5 ≤ sin (θ+e*r) := by
  have ha : |e*r| = r := by
    rw [abs_mul,abs_of_pos (widths_pos hr)]
    rcases sq_eq_one_iff.mp he with h|h <;> simp [h]
  have hb := abs_le.mp ha.le
  have h := abs_le.mpr (show -(54/100:ℝ) ≤ π/2-(θ+e*r) ∧ π/2-(θ+e*r) ≤ 54/100 from
    ⟨by linarith only [ht.2,hb.2,hr.2],by linarith only [ht.1,hb.1,hr.2]⟩)
  have hc := (abs_sin_le_abs (x := π/2-(θ+e*r))).trans h
  rw [sin_pi_div_two_sub] at hc
  have hs := one_sub_sq_div_two_le_cos (x := π/2-(θ+e*r))
  rw [cos_pi_div_two_sub] at hs
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hh
  exact ⟨by linarith only [hc],by linarith only [hh,hs]⟩

theorem left_bend (he : e^2 = 1) (ht : θ ∈ belt) (hr : r ∈ widths) :
    |(bends e θ r).1| ≤ 3/4 := by
  obtain ⟨hc,hs⟩ := seam_bounds he ht hr
  have hp : 0 < sin (θ+e*r) := by linarith only [hs]
  have ha : |e| = 1 := by rcases sq_eq_one_iff.mp he with h|h <;> simp [h]
  change |e*bend _| ≤ _
  rw [abs_mul,ha,one_mul,bend,abs_div,abs_neg,abs_of_pos hp,div_le_iff₀ hp]
  linarith only [hc,hs]

theorem right_bend (hr : r ∈ widths) : bend r ∈ Icc (-3) (-(3/2)) := by
  obtain ⟨hl,hu,hc⟩ := radius_bounds hr
  have hp : 0 < sin r := by linarith only [hl]
  rw [mem_Icc,bend,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor
  · linarith only [hl,cos_le_one r]
  · linarith only [hu,hc]

theorem bends_core (he : e^2 = 1) (ht : θ ∈ belt) (hr : r ∈ widths) :
    bends e θ r ∈ core := by
  have hl := left_bend he ht hr
  obtain ⟨ha,hb⟩ := right_bend hr
  change _ ∧ |bend r| ≤ 8 ∧ 1/2 ≤ |(bends e θ r).1 - bend r|
  refine ⟨by linarith only [hl],abs_le.mpr ⟨by linarith only [ha],by linarith only [hb]⟩,
    le_trans ?_ (le_abs_self _)⟩
  linarith only [(abs_le.mp hl).1,hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip
end

/-! The physical tube with arbitrary initial longitude in the moving
contact coordinates. The outside observation only sees points which
miss every cap in the new tube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip

open Real Set Biarc
open Refined.Latitude (belt widths height mem_tube)
open UniqueCFT.Entropy.Sweep.ArcLoop (rotated mem)
open scoped Pointwise

variable {θ r a b h d : ℝ} {z : ℂ}

theorem rotate_altitude (θ s : ℝ) (z : ℂ) :
    height θ 0 (rotation (Circle.exp (-s)) z) = altitude θ s (stereo z) := by
  rw [height,LinearIsometryEquiv.norm_map,cos_zero,sin_zero,rotation_apply,
    Circle.coe_exp,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,
    cos_neg,sin_neg,altitude,east,stereo_zero,stereo_one,stereo_two]
  simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

theorem mem_tube_altitude (ht : θ ∈ belt) (hr : r ∈ widths) :
    z ∈ tube (θ,r) a b ↔ ∃ s ∈ Icc a b, cos r < altitude θ s (stereo z) := by
  have hp := orbit_pos (z := (θ,r)) ⟨ht,hr⟩
  rw [tube,Physical.arc,Physical.arc_scale hp,mem]
  refine exists_congr fun s => and_congr_right fun _ => ?_
  have hi := mem_tube (z := rotation (Circle.exp (-s)) z) (h := 0) ht hr
  rw [Refined.Latitude.tube,Physical.arc,Physical.arc_scale hp] at hi
  have hm := rotated (Level.orbit (θ,r)*1)
    (Level.orbit (θ,r)*Physical.thickness (Loop.Ratio.radius (θ,r))) s s (-s) z
  rw [neg_add_cancel] at hm
  rw [← hm,mem] at hi
  simpa only [Icc_self,mem_singleton_iff,exists_eq_left,rotate_altitude] using hi

theorem remote_altitude (ht : θ ∈ belt) (hr : r ∈ widths) (hz : z ∈ remote (θ,r) h d) :
    (∃ s ∈ Icc 0 (π+π/2-d), cos r < altitude θ s (stereo z)) ∧
    ∀ s ∈ Icc (-d) h, altitude θ s (stereo z) ≤ cos r := by
  obtain ⟨y,⟨hy,hx⟩,rfl⟩ := hz
  refine ⟨(mem_tube_altitude ht hr).mp ⟨y,hy,rfl⟩,fun s hs => le_of_not_gt fun hi => ?_⟩
  obtain ⟨w,hw,he⟩ := (mem_tube_altitude ht hr).mpr ⟨s,hs,hi⟩
  have hp := orbit_pos (z := (θ,r)) ⟨ht,hr⟩
  have hh : w = y := by
    have hi' := congrArg (fun t : ℂ => (Level.orbit (θ,r))⁻¹ • t) he
    simpa only [inv_smul_smul₀ hp.ne'] using hi'
  exact hx (subset_closure (hh ▸ hw))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip
end

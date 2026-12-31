module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Tactic.Ring
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Chart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform control of the two physical lengths in the scaled chart.
The estimates hold on a fixed multiple of the magnetic radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Motion (LengthPair Carries)
open scoped Topology
open scoped Classical

def window (L : ℝ) (p y : Point 2) := (1+quadratic p) • (L⁻¹ • y) - p

def density (d L : ℝ) (p : Point 2) := Optics.intensity d (logSize L p)

def ceiling := exp 10
def floor := exp (-1000)

variable {p y : Point 2} {L d : ℝ}

theorem log_eq (L : ℝ) (p y : Point 2) :
    logSize L p y = Motion.base (window L p y) - Motion.base p := by
  simp only [logSize,Motion.movingLength,one_smul,window,Motion.base]
  exact log_div (add_pos_of_pos_of_nonneg one_pos (quadratic_nonneg _)).ne'
    (add_pos_of_pos_of_nonneg one_pos (quadratic_nonneg _)).ne'

theorem log_smooth (L : ℝ) (p : Point 2) : ContDiff ℝ 1 (logSize L p) := by
  have hm := Optics.smooth (L := Motion.base) (by
    rw [Motion.Round,sub_self]
    exact Motion.SmoothTest.const 0)
  rw [show logSize L p = fun y => Motion.base (window L p y) - Motion.base p from
    funext (log_eq _ _)]
  exact (hm.comp ((contDiff_id.const_smul _).const_smul _ |>.sub contDiff_const)).sub contDiff_const

theorem smooth (d L : ℝ) (p : Point 2) : ContDiff ℝ 1 (density d L p) :=
  (contDiff_const.mul (log_smooth L p)).exp

theorem window_bound (hL : 1 ≤ L) (hp : radius p ≤ 2) (hy : ‖y‖ ≤ 5*L) :
    ‖window L p y‖ ≤ 12 := by
  have hL' := zero_lt_one.trans_le hL
  have hq : quadratic p ≤ 1 := by
    rw [quadratic]
    linarith only [pow_le_pow_left₀ (show 0 ≤ radius p from sqrt_nonneg _) hp 2]
  apply (norm_sub_le ..).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hL'.le),
    Real.norm_of_nonneg (add_nonneg zero_le_one (quadratic_nonneg _))]
  have hr : L⁻¹ * ‖y‖ ≤ 5 := by rw [inv_mul_eq_div,div_le_iff₀ hL']; exact hy
  have hm := mul_le_mul (add_le_add le_rfl hq) hr (mul_nonneg (inv_nonneg.mpr hL'.le)
    (norm_nonneg y)) (by norm_num : (0:ℝ) ≤ 1+1)
  linarith only [hm,(Collision.norm_le_radius p).trans hp]

theorem log_bounds (y : Point 2) : Motion.base y ∈ Icc 0 (quadratic y) := by
  have h := quadratic_nonneg y
  exact ⟨log_nonneg (le_add_of_nonneg_right h),
    (log_le_sub_one_of_pos (show 0 < 1+quadratic y by positivity)).trans_eq (by ring)⟩

theorem log_lower (L : ℝ) (hp : radius p ≤ 2) (y : Point 2) : -1 ≤ logSize L p y := by
  rw [log_eq]
  have h := (log_bounds p).2
  rw [quadratic] at h
  linarith only [h,(log_bounds (window L p y)).1,
    pow_le_pow_left₀ (show 0 ≤ radius p from sqrt_nonneg _) hp 2]

theorem log_local (hL : 1 ≤ L) (hp : radius p ≤ 2) (hy : ‖y‖ ≤ 5*L) :
    |logSize L p y| ≤ 200 := by
  refine abs_le.mpr ⟨by linarith only [log_lower L hp y],?_⟩
  rw [log_eq]
  have he := (log_bounds (window L p y)).2
  rw [quadratic] at he
  have hx : radius (window L p y) ≤ 24 := by
    exact (Collision.Ring.radius_le_two_norm _).trans (by linarith only [window_bound hL hp hy])
  linarith only [he,(log_bounds p).1,
    pow_le_pow_left₀ (show 0 ≤ radius (window L p y) from sqrt_nonneg _) hx 2]

theorem range (hd : d ∈ Icc 2 3) (L : ℝ) (hp : radius p ≤ 2) (y : Point 2) :
    density d L p y ∈ Icc 0 ceiling := by
  refine ⟨(exp_pos _).le,exp_le_exp.mpr ?_⟩
  linarith only [hd.2,mul_le_mul_of_nonneg_left (log_lower L hp y)
    (by linarith only [hd.1] : 0 ≤ d)]

theorem positive (hd : d ∈ Icc 2 3) (hL : 1 ≤ L) (hp : radius p ≤ 2)
    (hy : ‖y‖ ≤ 5*L) : floor ≤ density d L p y := by
  refine exp_le_exp.mpr ?_
  linarith only [hd.2,mul_le_mul_of_nonneg_left (abs_le.mp (log_local hL hp hy)).2
    (by linarith only [hd.1] : 0 ≤ d)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end

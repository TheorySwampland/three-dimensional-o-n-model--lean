module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Ring.Data
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Length
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Outer and inner radii in the original frame. Only the support
of the actual window is used. The radii do not depend on the
auxiliary chord parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Radial

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Source.Gate (width width_pos)
open scoped Topology

variable {t s u h R q a b r L : ℝ} {x : Point 2}

open Critical NonGaussian Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_one cut_zero cut_smooth)
open Source.Lattice (Window probe active_gap)

namespace Data

variable {d : Data} (e : d.Valid)
include e

def upper (d : Data) := 2*exp d.n/√d.s

def lower (d : Data) := exp (-d.n)/√d.s

theorem upper_pos : 0 < d.upper := div_pos (by positivity) (sqrt_pos.mpr e.curve)

theorem lower_pos : 0 < d.lower := div_pos (exp_pos _) (sqrt_pos.mpr e.curve)

omit e in
theorem active (h : d.read u x ≠ 0) : Source.Cap.window d.n (atPoint d.s x) ≠ 0 :=
  left_ne_zero_of_mul (left_ne_zero_of_mul h)

theorem lower_bound (h : d.read u x ≠ 0) : d.lower ≤ ‖x‖ := by
  have hp := active_gap e.window (le_refl _) (active h)
  rw [atPoint,norm_smul,norm_neg,Real.norm_of_nonneg (sqrt_nonneg _)] at hp
  rw [lower,div_le_iff₀ (sqrt_pos.mpr e.curve),mul_comm]
  exact hp.le

theorem upper_bound (h : d.read u x ≠ 0) : ‖x‖ ≤ d.upper := by
  have hh := active h
  rw [Angular.window_eq e.curve] at hh
  have he := lt_of_not_ge fun ha => (right_ne_zero_of_mul hh) (Source.Cap.gate_zero ha)
  have ht := exp_pos d.n
  have hs := sqrt_pos.mpr e.curve
  have hc := e.curve
  rw [exp_neg,inv_lt_inv₀ ht (D_pos hc.le _)] at he
  have hr := one_le_exp e.window
  rw [upper,le_div_iff₀ hs,← sq_le_sq₀ (by positivity) (by positivity),mul_pow,Real.sq_sqrt hc.le]
  unfold Source.Motion.D Q at he
  linarith only [he,mul_le_mul_of_nonneg_left (Source.Lattice.quadratic_lower x) hc.le,
    le_mul_of_one_le_right ht.le hr]

theorem compact (u : ℝ) : HasCompactSupport (d.read u) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0:Point 2) d.upper) fun x hx => ?_
  exact mem_closedBall_zero_iff.mpr (upper_bound e hx)

theorem cut_integrable (hu : 0 ≤ u) (R : ℝ) : Integrable (fun x => cut R x * d.read u x) :=
  ((cut_smooth _).continuous.mul (read_continuous e hu)).integrable_of_hasCompactSupport
    (HasCompactSupport.mul_left (compact e _))

theorem band_zero (hr : 0 < R) (h : 10*R < d.lower ∨ d.upper < R/10) :
    d.band R = 0 := by
  have he (u : ℝ) (x : Point 2) : d.slice R u x = 0 := by
    by_contra hh
    change Angular.shell R x * d.read u x ≠ 0 at hh
    have hx := Angular.shell_location hr (left_ne_zero_of_mul hh)
    have hy := right_ne_zero_of_mul hh
    exact h.elim (fun h => h.not_ge ((lower_bound e hy).trans hx.2))
      (fun h => h.not_ge (hx.1.trans (upper_bound e hy)))
  simp only [band,he,integral_zero,intervalIntegral.integral_zero]

end Data
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Radial
end

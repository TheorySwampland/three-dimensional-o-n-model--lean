module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Direction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Length
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Elementary oscillation bounds for the logarithm of the radial
quadratic. Norms of points are measured in the maximum norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Profile

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point radius)
open Source.Motion
open Source.Gate (Data mark parameters ratio coeff polynomial denom depth depth_pos
  safe safe_eq safe_pos fixed factor factor_pos)
open scoped ContDiff Topology

variable {t s u A B : ℝ} {x y z v p : Point 2}

theorem depth_bound (x : Point 2) :
    depth x ^ 2 ≤ 5 * (1+Source.quadratic x) := by
  unfold depth
  linarith only [Source.Lattice.quadratic_lower x,sq_nonneg (‖x‖-4)]

theorem norm_bound (x : Point 2) : ‖x‖ ≤ 1+Source.quadratic x := by
  linarith only [Source.Lattice.quadratic_lower x,sq_nonneg (‖x‖-2)]

theorem log_comparison {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : |a-b| ≤ b/2) : |log a-log b| ≤ 1 := by
  have he := abs_le.mp hc
  have h₁ := log_le_sub_one_of_pos (div_pos ha hb)
  have h₂ := log_le_sub_one_of_pos (div_pos hb ha)
  rw [log_div ha.ne' hb.ne'] at h₁
  rw [log_div hb.ne' ha.ne'] at h₂
  have hh : a/b ≤ 2 := (div_le_iff₀ hb).mpr (by linarith only [he,hb])
  have hi : b/a ≤ 2 := (div_le_iff₀ ha).mpr (by linarith only [he])
  exact abs_le.mpr ⟨by linarith only [h₂,hi],by linarith only [h₁,hh]⟩

theorem positive (x : Point 2) : 0 < 1+Source.quadratic x :=
  add_pos_of_pos_of_nonneg one_pos (Source.quadratic_nonneg x)

theorem radial_upper (h : ‖x-y‖ ≤ 2) :
    log (1+Source.quadratic x) - log (1+Source.quadratic y) ≤ 4*‖x-y‖ := by
  have hh := log_le_sub_one_of_pos (div_pos (positive x) (positive y))
  rw [log_div (positive x).ne' (positive y).ne'] at hh
  refine hh.trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ (positive y)]
  have hv : ‖x‖+‖y‖ ≤ 4*(1+Source.quadratic y) := by
    have he := norm_le_norm_add_norm_sub y x
    rw [norm_sub_rev] at he
    linarith only [he,h,norm_bound y,Source.quadratic_nonneg y]
  linarith only [(le_abs_self _).trans (Patch.quadratic_delta x y),
    mul_le_mul_of_nonneg_right hv (norm_nonneg (x-y))]

theorem radial (h : ‖x-y‖ ≤ 2) :
    |log (1+Source.quadratic x)-log (1+Source.quadratic y)| ≤ 4*‖x-y‖ := by
  have hh := radial_upper (x := y) (y := x) (by rwa [norm_sub_rev])
  rw [norm_sub_rev] at hh
  exact abs_le.mpr ⟨by linarith only [hh],radial_upper h⟩

theorem relative {r : ℝ} (hr : |r-1| ≤ 1/25) (hx : ‖x-y‖ ≤ depth y/25) :
    |(1+Source.quadratic x) - r*(1+Source.quadratic y)| ≤ 12/25*(1+Source.quadratic y) := by
  have hh : ‖x‖+‖y‖ ≤ 21/10 * depth y := by
    have he := norm_le_norm_add_norm_sub y x
    rw [norm_sub_rev] at he
    unfold depth at *
    linarith only [he,hx,norm_nonneg y]
  have he := (Patch.quadratic_delta x y).trans
    (mul_le_mul hh hx (norm_nonneg _) (by have := depth_pos y; positivity))
  have hp : |(r-1)*(1+Source.quadratic y)| ≤ 1/25*(1+Source.quadratic y) := by
    rw [abs_mul,abs_of_pos (positive y)]
    exact mul_le_mul_of_nonneg_right hr (positive y).le
  rw [abs_le] at he hp ⊢
  constructor <;> linarith only [he,hp,depth_bound y,positive y]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Profile
end

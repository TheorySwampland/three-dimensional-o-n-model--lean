module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cap.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cap.Continuity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cap.Lipschitz
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Turn
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quantitative bounds on a rotated chart, including antipodal directions and the point removed by stereographic projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Chart

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point radius)
open Motion
open Equator.Quiet.Sphere (chord turn turn_twice turn_ne chord_turn smooth_weight)
open Equator.Quiet.Sphere renaming weight → sphereDensity, weight_pos → sphereDensity_pos, factor → scale, factor_pos → scale_pos
open scoped Topology ContDiff
variable {p z x y : Point 2} {ε δ r : ℝ}

theorem chord_difference (p x y : Point 2) :
    |chord p x - chord p y| ≤ 2*√(chord x y) := by
  let S := {q | |chord x q - chord y q| ≤ 2*√(chord x y)}
  have hs : IsClosed S :=
    isClosed_le ((Cap.smooth_chord x).continuous.sub (Cap.smooth_chord y).continuous).abs
      continuous_const
  have ha : ∀ᵐ q ∂volume, q ∈ S := by
    filter_upwards [Cap.ae_chart (Cap.chord_range x),Cap.ae_chart (Cap.chord_range y)]
      with q hx hy
    rw [Cap.chord_comm] at hx hy
    exact show |chord x q - chord y q| ≤ _ by
      rw [Cap.chord_comm x,Cap.chord_comm y]
      exact Cap.chord_lipschitz hx.2 hy.2
  have hp : p ∈ closure S := Measure.dense_of_ae ha p
  rw [hs.closure_eq] at hp
  rw [Cap.chord_comm p x,Cap.chord_comm p y]
  exact hp

theorem pole (hx : x ≠ p) :
    chord p x = 4 / (1 + radius (turn p x)^2 / 4) := by
  have he : 1 + quadratic (turn p x) = (1 + quadratic x)*scale p x := by
    apply (mul_inv_eq_iff_eq_mul₀ (scale_pos hx).ne').mp
    simpa [Equator.Quiet.Sphere.weight,Stress.Geometry.interaction_radius,quadratic,
      Real.rpow_neg (scale_pos hx).le] using Equator.Quiet.Sphere.weight_turn (-1) hx
  unfold quadratic at he
  rw [he,Cap.chord_comm,chord,scale]
  have hh := Stress.Geometry.radius_pos (sub_ne_zero.mpr hx)
  field_simp

def extent (ε : ℝ) := 4/ε + 2

theorem extent_pos (h : 0 < ε) : 0 < extent ε := by unfold extent; positivity

theorem turn_bound (he : 0 < ε) (h : ε ≤ chord p x) : ‖turn p x‖ ≤ extent ε := by
  have hx : x ≠ p := fun e => by rw [e,Cap.chord_self] at h; exact he.not_ge h
  rw [pole hx,le_div_iff₀ (by positivity)] at h
  refine ((Collision.norm_le_radius _).trans_eq (Stress.Geometry.interaction_radius _)).trans ?_
  have hh : 1 + radius (turn p x)^2/4 ≤ 4/ε :=
    (le_div_iff₀ he).mpr (by rwa [mul_comm])
  unfold extent
  linarith only [hh,sq_nonneg (radius (turn p x)-2)]

theorem turn_far (hx : x ≠ p) (h : chord p x ≤ 4 / (1+r^2)) : r ≤ ‖turn p x‖ := by
  rw [pole hx,div_le_div_iff₀ (by positivity) (by positivity)] at h
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have ht := pow_le_pow_left₀ (show 0 ≤ radius (turn p x) from sqrt_nonneg _)
    (Collision.Ring.radius_le_two_norm (turn p x)) 2
  linarith only [ht,h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Chart
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Turn.Geometry
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Subtract the constant at zero chord from the smoothed logarithm.
It stays smooth at the antipode and has quadratic contact at every
positive smoothing scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open scoped Topology

open Equator.Quiet.Sphere (chord turn chord_turn smooth_radius)
open scoped ContDiff

def chordLog (ρ : ℝ) (p x : Point 2) : ℝ := log (1 - chord p x / (4 * (1 + ρ)))

theorem chord_mem (p x : Point 2) : chord p x ∈ Icc 0 4 := by
  have ht : radius (p - x) ≤ radius p + radius x := by
    simp only [← Stress.Geometry.interaction_radius, Collision.radius_eq_length,
      NonGaussian.Harmonic.Magnetic.length, WithLp.toLp_sub]
    exact norm_sub_le _ _
  rw [chord]
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) ht 2).trans ?_
  linarith only [sq_nonneg (2 - radius p * radius x / 2)]

theorem chordLog_smooth {ρ : ℝ} (hρ : 0 < ρ) (p : Point 2) :
    ContDiff ℝ ∞ (chordLog ρ p) := by
  have hd : ContDiff ℝ ∞ (fun x : Point 2 =>
      (1 + radius p ^ 2 / 4) * (1 + radius x ^ 2 / 4)) :=
    contDiff_const.mul (contDiff_const.add (smooth_radius.div_const 4))
  have hc : ContDiff ℝ ∞ (chord p) :=
    (smooth_radius.comp (contDiff_const.sub contDiff_id)).div hd (fun _ => by positivity)
  refine (contDiff_const.sub (hc.div_const (4 * (1 + ρ)))).log fun x => ?_
  apply ne_of_gt
  exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith only [hρ, (chord_mem p x).2]))

theorem chordLog_turn (ρ : ℝ) {a p x : Point 2} (hp : p ≠ a) (hx : x ≠ a) :
    chordLog ρ (turn a p) (turn a x) = chordLog ρ p x := by
  rw [chordLog, chordLog, chord_turn hp hx]

theorem chord_origin (x : Point 2) : chord 0 x = radius x ^ 2 / (1 + quadratic x) := by
  have h₀ : radius (0 : Point 2) = 0 := by simp [radius]
  norm_num [chord, Stress.Geometry.radius_neg, h₀, quadratic]

private theorem complement (x : Point 2) :
    1 - chord 0 x / 4 = (1 + quadratic x)⁻¹ := by
  rw [chord_origin, quadratic]
  field_simp
  ring

theorem chordLog_origin (x : Point 2) :
    chordLog 0 0 x = -log (1 + quadratic x) := by
  rw [chordLog, add_zero, mul_one, complement, Real.log_inv]

theorem chordLog_bound {ρ : ℝ} (hρ : 0 < ρ) (x : Point 2) :
    |chordLog ρ 0 x| ≤ log (1 + quadratic x) := by
  have hq := quadratic_nonneg x
  have hc := (chord_mem 0 x).1
  have hl : (1 + quadratic x)⁻¹ ≤ 1 - chord 0 x / (4 * (1 + ρ)) := by
    rw [← complement]
    exact sub_le_sub_left (div_le_div_of_nonneg_left hc (by positivity) (by linarith only [hρ])) _
  have hp : 0 < (1 + quadratic x)⁻¹ := by positivity
  have hh := log_le_log hp hl
  rw [log_inv] at hh
  rw [chordLog, abs_of_nonpos (log_nonpos (hp.le.trans hl)
    (sub_le_self _ (div_nonneg hc (by positivity))))]
  exact neg_le.mp hh

theorem chordLog_limit (x : Point 2) :
    Tendsto (fun ρ => chordLog ρ 0 x) (𝓝[>] 0) (𝓝 (-log (1 + quadratic x))) := by
  have hq := quadratic_nonneg x
  have hp : 1 - chord 0 x / (4 * (1 + (0 : ℝ))) ≠ 0 := by
    rw [add_zero, mul_one, complement]
    positivity
  have hc : ContinuousAt (fun ρ => 1 - chord 0 x / (4 * (1 + ρ))) 0 := by
    fun_prop (disch := norm_num)
  rw [← chordLog_origin]
  exact (hc.log hp).continuousWithinAt.tendsto

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Chart.Pole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Plateau
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Reflect bounded tests through a finite pole. Compactly supported tests are zero near the missing point, while the plateau has an explicit extension. -/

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

open Equator.Quiet.Sphere (smooth_radius turn_affine)
open Insertion (plateau)

theorem turn_smooth (hx : x ≠ p) : ContDiffAt ℝ ∞ (turn p) x := by
  have hs : ContDiff ℝ ∞ (fun y : Point 2 => radius (y-p)^2) :=
    smooth_radius.comp (contDiff_id.sub contDiff_const)
  have he : ContDiffAt ℝ ∞ (scale p) x := contDiffAt_const.div hs.contDiffAt
    (pow_ne_zero _ (Stress.Geometry.radius_pos (sub_ne_zero.mpr hx)).ne')
  rw [show turn p = fun x => scale p x • (x-p) + p from funext (turn_affine p)]
  exact (he.smul (contDiffAt_id.sub contDiffAt_const)).add contDiffAt_const

open scoped Classical

def reflect (p : Point 2) (f : Point 2 → ℝ) (x : Point 2) :=
  if x = p then 0 else f (turn p x)

theorem reflect_turn {x p : Point 2} (hx : x ≠ p) (f : Point 2 → ℝ) :
    reflect p f (turn p x) = f x := by rw [reflect,ite_eq_right (turn_ne hx),turn_twice]

theorem reflect_test {f : Point 2 → ℝ} (hf : SmoothTest f)
    (hc : ∃ R : ℝ, ∀ x, R ≤ ‖x‖ → f x = 0) (p : Point 2) :
    SmoothTest (reflect p f) := by
  obtain ⟨B,hB⟩ := hf.2
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_,B,fun x => ?_⟩
  · by_cases hx : x = p
    · subst x
      obtain ⟨R,hR⟩ := hc
      have hh : chord p p < 4/(1+R^2) := by rw [Cap.chord_self]; positivity
      refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [((Cap.smooth_chord p).continuous.tendsto p).eventually_le_const hh]
        with x he
      by_cases hn : x = p
      · rw [reflect,ite_eq_left hn]
      rw [reflect,ite_eq_right hn,hR _ (turn_far hn he)]
    refine (hf.1.contDiffAt.comp x (turn_smooth hx)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hx] with y hy
    rw [reflect,ite_eq_right hy,Function.comp_apply]
  rw [reflect]
  split
  · rw [abs_zero]; exact (abs_nonneg _).trans (hB 0)
  exact hB _

def platform (ε : ℝ) (v q : Point 2) := smoothTransition (chord v q / (ε/4) - 1)

theorem platform_test (ε : ℝ) (v : Point 2) : SmoothTest (platform ε v) :=
  ⟨smoothTransition.contDiff.comp (((Cap.smooth_chord v).div_const _).sub contDiff_const),
    1,fun _ => by rw [platform,abs_of_nonneg (smoothTransition.nonneg _)]; exact smoothTransition.le_one _⟩

theorem platform_turn (hp : p ≠ 0) (hx : x ≠ p) (ε : ℝ) :
    platform ε (turn p 0) (turn p x) = plateau ε x := by
  rw [platform,chord_turn hp.symm hx]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Chart
end

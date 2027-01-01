module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Chart.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Variation.Local
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At every fixed positive separation, differentiating the transported pair only multiplies the new-chart derivative by the endpoint factors. -/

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

open Critical Stress.Fixed
open Optics (Whole intensity result)
open Equator.Quiet.Profile.Insertion (Frame)

variable {u : Ultrafilter ℕ} {F : ℕ → Frame} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {a q w l : ℕ → ℝ} {C d h T : ℝ} {φ : ℝ → ℝ}
    (h₀ : Cloud.Route u F ν a q w l C φ)
    (A : Mixed.Table u ν (Cloud.time F) (Reference.reading F a))
    (hρ : ∀ i, (F i).ρ = l i^2)
    (hx : Mixed.Scalar u (Cloud.time F) (Reference.reading F a))
    (hd : 2 ≤ d)


def constant (p : Point 2) (r ε δ : ℝ) :=
  limit r ε ^ 6 * scale p 0 ^ 3 * floor (extent δ)

theorem constant_pos (hp : p ≠ 0) (hr : 0 < r) (hε : 0 < ε) (δ : ℝ) :
    0 < constant p r ε δ :=
  mul_pos (mul_pos (pow_pos (limit_pos hr hε) _) (pow_pos (scale_pos hp.symm) _)) (floor_pos _)

include h₀ hx hd

theorem normalized (hc : Covariant (result A φ d)) (hT : 0 < T)
    (hv : FrameAt r ε δ p z) {D E : Point 2 → ℝ} (hD : SmoothTest D)
    (hE : SmoothTest E) (he : ∀ x, x ≠ p → E (turn p x) = D x) :
    |Cap.slope (unitField (result A φ d) d) d T z D| ≤
      sphereDensity 3 z * constant p r ε δ *
        |Variation.slope (result A φ d) (place (turn p 0) (limit r ε) (-(log T/d)))
          (transfer (turn p 0) (limit r ε) E) (point p (limit r ε) z)| := by
  let a := limit r ε
  have ha := limit_pos hv.radius hv.positive
  have hn : d ≠ 0 := by linarith only [hd]
  let g (t : ℝ) := result A φ d
    (place (turn p 0) a (-(log T/d)) + t • transfer (turn p 0) a E) 0 (point p a z)
  have hu : Cap.profile (unitField (result A φ d) d) d T z D = fun t => payment p a z * g t := by
    funext t
    rw [Motion.profile_eq _ hn hT]
    exact carry h₀ A hx hd hc ha hv.pole_ne hv.mark hv.right hD hE he (-(log T/d)) t
  have hp : 0 < payment p a z := mul_pos (mul_pos (pow_pos ha _)
    (pow_pos (scale_pos hv.pole_ne.symm) _)) (pow_pos (scale_pos hv.right) _)
  rw [Cap.slope,hu,deriv_const_mul_field,abs_mul,abs_of_pos hp]
  exact mul_le_mul_of_nonneg_right hv.pay (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Chart
end

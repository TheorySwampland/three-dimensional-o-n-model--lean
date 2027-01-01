module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Chart.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Resolve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Chart.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Variation.Continuous
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single plateau controls the point mass for all separated pairs, including those approaching infinity in the original chart. -/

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

open Insertion (plateau)
include h₀ hρ hx hd

theorem bound (hc : Covariant (result A φ d)) (hT : 0 < T)
    (hε : 0 < ε) :
    ∃ K ≥ (0:ℝ), ∀ z, ε ≤ chord 0 z →
      |Cap.slope (unitField (result A φ d) d) d T z (plateau ε)| ≤ sphereDensity 3 z * K := by
  refine cover h₀.setup.large hε (aperture_pos 1 hε)
    (P := fun K z => |Cap.slope (unitField (result A φ d) d) d T z (plateau ε)| ≤
      sphereDensity 3 z * K) ?_ ?_
  · exact fun {_ _ z} _ h hu => hu.trans (mul_le_mul_of_nonneg_left h (sphereDensity_pos 3 z).le)
  intro p hp δ hδ
  let a := limit 1 ε
  have ha := limit_pos one_pos hε
  have hv := place_whole hd ha (turn p 0) (-(log T/d))
  have ht := transfer_test (platform_test ε (turn p 0)) (turn p 0) a
  obtain ⟨K,hK,hk⟩ := Variation.bound h₀ A hρ hv (place_smooth ..) ht
    (a * (extent δ + extent (ε/2)))
  refine ⟨constant p 1 ε δ*K,mul_nonneg (constant_pos hp one_pos hε _).le hK,fun z hz he => ?_⟩
  have hw : FrameAt 1 ε δ p z := ⟨one_pos,hε,hδ,hp,hz,he⟩
  refine (normalized h₀ A hx hd hc hT hw (test_plateau ε) (platform_test ε (turn p 0))
    (fun _ h => platform_turn hp h _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (hk _ hw.distant)
    (mul_nonneg (sphereDensity_pos _ _).le (constant_pos hp one_pos hε _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Chart
end

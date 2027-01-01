module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Chart.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Chart.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Chart.Normalize
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Apply the physical annular bound in the rotated chart, leaving no test-dependent constant. -/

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

open Equator.Quiet.Profile.Insertion (Rate)

def Confined (f : Point 2 → ℝ) := ∃ R : ℝ, ∀ x, R ≤ ‖x‖ → f x = 0

def short (P : LengthPair) (d T ε K : ℝ) (z : Point 2) : Prop :=
  ∀ f, Vanishes z f → Away z ε f → Confined f →
    |Cap.slope (unitField P d) d T z f| ≤ sphereDensity 3 z * K * fare z f

variable (hA : ∀ᶠ i in u, IsBoundedObservable (F i).A)
include h₀ hρ hx hd hA

theorem close_bound (hc : Covariant (result A φ d)) (hT : 0 < T) (hε : 0 < ε)
    (P : Rate ν) :
    ∃ K ≥ (0:ℝ), ∀ z, ε ≤ chord 0 z → short (result A φ d) d T ε K z := by
  let r := Wall.span P
  have hr := Wall.span_pos P
  refine cover h₀.setup.large hε (aperture_pos r hε)
    (P := fun K z => short (result A φ d) d T ε K z) ?_ ?_
  · intro A B z _ he hv f hf hh ht
    exact (hv f hf hh ht).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he (sphereDensity_pos ..).le) (fare_pos ..))
  intro p hp δ hδ
  let L := place (turn p 0) (limit r ε) (-(log T/d))
  have ha := limit_pos hr hε
  have hw : Whole (intensity d L) := place_whole hd ha _ _
  obtain ⟨K,hK,hk⟩ := Variation.local_bound h₀ A hρ hA P hw (place_smooth ..)
    (limit r ε * (extent δ + extent (ε/2)))
  let B := limit r ε ^ 3 * (factor (limit r ε)*floor (extent (ε/2)))
  have hB : 0 < B :=
    mul_pos (pow_pos ha _) (mul_pos (Chart.factor_pos ha) (floor_pos _))
  have hm := constant_pos hp hr hε δ
  refine ⟨constant p r ε δ*K*B,by positivity,fun z hz he f hf hh ht => ?_⟩
  have h : FrameAt r ε δ p z := ⟨hr,hε,hδ,hp,hz,he⟩
  have hg := reflect_test hf.1 ht p
  have hu := normalized h₀ A hx hd hc hT h hf.1 hg (fun _ hx => reflect_turn hx f)
  obtain ⟨hi,hs⟩ := transfer_cost ha hp (h.support hh) hf hg (fun _ hx => reflect_turn hx f)
  have hv := hk _ h.distant _ (transfer_test hg _ _) (h.zero hf.2.1) (h.local_support hh) hi
  have hn := hv.trans (mul_le_mul_of_nonneg_left hs hK)
  exact (hu.trans (mul_le_mul_of_nonneg_left hn
    (mul_nonneg (sphereDensity_pos _ _).le hm.le))).trans_eq (by unfold B; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Chart
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Chart.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Optics.Symmetry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The actual sequence yields an endpoint mass and a jointly measurable charge density for every round intensity and separation. -/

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

variable (hA : ∀ᶠ i in u, IsBoundedObservable (F i).A)

include h₀ hρ hx hd hA

theorem bounds (hc : Covariant (result A φ d)) (hT : 0 < T) (hε : 0 < ε) :
    ∃ K, Bounds (result A φ d) d T ε K := by
  obtain ⟨P⟩ := Equator.Quiet.Profile.Insertion.rate h₀.setup.free
  have hi := small_pos hε
  have hp := Surface.differentiable h₀ A hρ hA hd
  have hn : d ≠ 0 := by linarith only [hd]
  have hs := Optics.symmetry A h₀.setup.top φ d
  obtain ⟨K,hK,hk⟩ := close_bound h₀ A hρ hx hd hA hc hT hi P
  have he := extend h₀ A hρ hd hT hK hi hk
  obtain ⟨M,hM,hm⟩ := bound h₀ A hρ hx hd hc hT hε
  let B := M + 2*K
  refine ⟨B,by unfold B; positivity,fun z hz => ?_,fun z hz f hf => ?_⟩
  · exact (hm _ hz.le).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity)) (sphereDensity_pos _ _).le)
  have hz' : z ≠ 0 := fun hj => hε.not_ge (hz.le.trans_eq (by rw [hj,Cap.chord_self]))
  rw [← fare_eq]
  refine le_of_tendsto (exhaust h₀ A hρ hd hT hz' hf.1).abs ?_
  filter_upwards [self_mem_nhdsWithin] with s hs'
  refine (confined_bound hs hc hn hp hT hε hK he hz.le (truncate_test hf s)
    (truncate_confined _ hs')).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hM)
    (sphereDensity_pos _ _).le) (fare_mono (truncate_test hf s) hf (fun _ => truncate_le ..))
    (fare_pos ..) (mul_nonneg (sphereDensity_pos _ _).le (by unfold B; positivity))

theorem physical
    (ht : ∀ p, Carries (result A φ d) (turn p) (scale p))
    (hm : ∀ t s : ℝ, 0 < s → Carries (result A φ d) (mapped t s 0 0) (multiplier t s 0 0)) :
    Lattice.Represented (unitField (result A φ d) d) d :=
  represented (Surface.differentiable h₀ A hρ hA hd) (by linarith only [hd])
    (fun _ hT _ hε => measured h₀ A hρ hA hd hT hε)
    (fun _ hT _ hε => bounds h₀ A hρ hx hd hA (covariant ht hm) hT hε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Chart
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Chart.Exhaust
import Mathlib.Tactic.Positivity

/-! Exchange the marked points by a spherical reflection to charge directions supported away from the first mark. -/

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

variable {P : LengthPair} {f : Point 2 → ℝ}

def NearCost (P : LengthPair) (d T ε K : ℝ) : Prop :=
  ∀ z, ε ≤ chord 0 z → ∀ f, Vanishes z f → Away z ε f →
    |Cap.slope (unitField P d) d T z f| ≤ sphereDensity 3 z * K * fare z f

include h₀ hρ hd in
theorem extend (hT : 0 < T) {K : ℝ} (hk : 0 ≤ K) (hε : 0 < ε)
    (hh : ∀ z, ε ≤ chord 0 z → short (result A φ d) d T ε K z) :
    NearCost (result A φ d) d T ε K := by
  intro z hz f hf ha
  have hn : z ≠ 0 := fun he => hε.not_ge (hz.trans_eq (by rw [he,Cap.chord_self]))
  refine le_of_tendsto (exhaust h₀ A hρ hd hT hn hf.1).abs ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hb : Away z ε (truncate f s) :=
    fun y hy => ha y fun h => hy (by simp [truncate,h])
  refine (hh z hz _ (truncate_test hf s) hb (truncate_confined f hs)).trans ?_
  exact mul_le_mul_of_nonneg_left (fare_mono (truncate_test hf s) hf (fun _ => truncate_le ..))
    (mul_nonneg (sphereDensity_pos ..).le hk)

theorem opposite (hs : ∀ L x y, P L x y = P L y x) (hc : Covariant P)
    (hT : 0 < T) {K : ℝ} (h : NearCost P d T ε K)
    (hz : ε ≤ chord 0 z) (hz' : z ≠ 0)
    (hf : Vanishes z f) (ha : Away 0 ε f) (ht : Confined f) :
    |Cap.slope (unitField P d) d T z f| ≤ sphereDensity 3 z * K * fare z f := by
  obtain ⟨p,hp,he⟩ := Equator.Quiet.Sphere.turn_origin hz'
  have hj : z ≠ p := by rw [← he]; exact turn_ne hp.symm
  have hu : turn p z = 0 := by rw [← he,turn_twice]
  let g := reflect p f
  have hg : Vanishes z g := by
    refine ⟨reflect_test hf.1 ht p,?_,?_⟩
    · rw [← hu,show g (turn p z) = _ from reflect_turn hj f,hf.2.2]
    rw [← he,show g (turn p 0) = _ from reflect_turn hp.symm f,hf.2.1]
  have he' : Away z ε g := by
    intro x hx
    have hn : x ≠ p := fun he => hx (by simp [g,reflect,he])
    change reflect p f x ≠ 0 at hx
    rw [reflect,ite_eq_right hn] at hx
    rw [← chord_turn hj hn,hu]
    exact ha _ hx
  have hv : Cap.profile (unitField P d) d T z g = Cap.profile (unitField P d) d T z f := by
    funext t
    unfold Cap.profile
    refine turn_exchange d hs hc.reflect hz' hp he
      (contDiff_const.mul (contDiff_const.mul (contDiff_const.mul hg.1.1)).exp)
      (contDiff_const.mul (contDiff_const.mul (contDiff_const.mul hf.1.1)).exp)
      (fun _ => by positivity) (fun _ => by positivity) ?_
    intro x hx
    rw [show g (turn p x) = f x from reflect_turn hx f]
  have hm := h z hz g hg he'
  rw [fare_swap hp he (f := f) (g := g) (fun _ hx => reflect_turn hx f),Cap.slope,hv] at hm
  exact hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Chart
end

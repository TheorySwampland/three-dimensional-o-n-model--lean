module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Transport

/-! The iterated integral of the limiting cell response is the
limit of its compact boxes. This uses exact changes of variables
and integrability of the subtracted spherical response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open Critical Motion
open scoped Topology

open Diagonal (Kernel Representation ProbeBound testedPulse duration trajectory time_inside)
open Diagonal (unitProbe change_trajectory)

variable {K : Kernel} {m : Point 2 → ℝ} {d t s ε C n h : ℝ} {P : LengthPair}

def measure : Measure Coordinates := (duration.prod volume).prod volume

theorem box_as_region (hd : d ≠ 0) (hs : 0 < s) (hh : 0 < h)
    (r : Representation (unitField P d) d (s ^ (-(d/2))) ε C K m) (B : ProbeBound n h)
    (hc : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, Carries P (mapped t s x u) (multiplier t s x u))
    (R : ℝ) :
    boxIntegral R (continuum P t s ε n h) =
      s ^ (3/2 : ℝ) * ∫ v in region t s R, testedPulse K m ε n h v ∂measure := by
  have hm := measurable_region t s R
  have hi := (r.tested_integrable B).indicator hm
  rw [box_integral_eq, measure, ← integral_indicator hm, integral_prod _ hi,
    integral_prod _ hi.integral_prod_left, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [time_inside] with u hu
  rw [← outer_scale hs]
  exact integral_congr_ae (.of_forall fun x => restricted_integral hd hs hu.1 hh r B (hc u hu x) R)

theorem trajectory_as_full (hd : d ≠ 0) (hs : 0 < s) (hh : 0 < h)
    (r : Representation (unitField P d) d (s ^ (-(d/2))) ε C K m) (B : ProbeBound n h)
    (hc : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, Carries P (mapped t s x u) (multiplier t s x u)) :
    trajectory P t s ε n h = s ^ (3/2 : ℝ) * ∫ v, testedPulse K m ε n h v ∂measure := by
  have hi := r.tested_integrable B
  rw [change_trajectory hd hs hh hc, measure, integral_prod _ hi, integral_prod _ hi.integral_prod_left]
  simp only [unitProbe, r.window_moment hh B]

theorem continuum_limit (hd : d ≠ 0) (hs : 0 < s) (hh : 0 < h)
    (r : Representation (unitField P d) d (s ^ (-(d/2))) ε C K m) (B : ProbeBound n h)
    (hc : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, Carries P (mapped t s x u) (multiplier t s x u)) :
    Tendsto (fun R => boxIntegral R (continuum P t s ε n h)) atTop
      (𝓝 (trajectory P t s ε n h)) := by
  have hl := tendsto_setIntegral_of_monotone (measurable_region t s) (region_mono t s)
    (r.tested_integrable B).integrableOn
  rw [region_all, setIntegral_univ] at hl
  simp only [box_as_region hd hs hh r B hc, trajectory_as_full hd hs hh r B hc]
  exact hl.const_mul _


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end

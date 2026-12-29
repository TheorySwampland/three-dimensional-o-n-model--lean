module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Bootstrap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Bootstrap.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Plane
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The physical half-disk budget and the arm history

The weak logarithmic half-disk bound gives a finite weighted budget at
every radius. Only after estimating the historical arms do we form their
weighted supremum. A delayed recurrence on the half-disk budget then
controls both quantities uniformly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse.Bootstrap

open MeasureTheory Set Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step Arm.Slot.Step.Jump
open Window.Pulse
open StatisticalMechanics
open NonGaussian (betaChi)
open Plane (entropy)
open Variation.Wedge (budget budget_nonneg budget_mono budget_half growth)

variable {S : Finset Sweep.Site → ℝ} {M C D K : ℝ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)}

def FlatPrice (S : Finset Sweep.Site → ℝ) : Prop :=
  ∃ C > (0:ℝ), ∃ D > (0:ℝ), ∀ r ≥ D, ∀ e > (0:ℝ), e ≤ r/1000 →
    Flat.one S (6*r/5) (4*r) r e ≤
      C*(1+(peak S (8*r/5) + future (budget S) (8*r/5)))*√(e/r)

def Recurrence (S : Finset Sweep.Site → ℝ) : Prop :=
  ∃ D ≥ (0:ℝ), ∃ N : ℕ, ∀ r > (0:ℝ),
    budget S r ≤ D + (1/4) * future (budget S) (r*2^N)

theorem log_bound (hν : IsFreeBoundaryState betaChi ν) :
    ∃ A ≥ (0:ℝ), ∀ r > (0:ℝ), budget (entropy ν) r ≤ A * (1 + log (2+r)) := by
  obtain ⟨_,_,hc,_,hw⟩ := Prior.rectangle
  have hs := Plane.strip hν
  have he := Probe.Straight.Side.exterior hν
  obtain ⟨_,hK,hh⟩ := Radial.half_bound (Plane.box hν) hs he hc hw
  exact growth hs he hK hh

theorem finite_budget (hν : IsFreeBoundaryState betaChi ν) :
    FiniteWeight (budget (entropy ν)) := by
  obtain ⟨_,ha,ha'⟩ := log_bound hν
  exact FiniteWeight.of_log ha ha'

theorem budget_order (hν : IsFreeBoundaryState betaChi ν) :
    MonotoneOn (budget (entropy ν)) (Ioi 0) ∧
      (∀ r > (0:ℝ), 0 ≤ future (budget (entropy ν)) r) := by
  obtain ⟨_,_,hc,_,hw⟩ := Prior.rectangle
  have hs := Plane.strip hν
  have he := Probe.Straight.Side.exterior hν
  obtain ⟨_,hK,hh⟩ := Radial.half_bound (Plane.box hν) hs he hc hw
  exact ⟨budget_mono hs he hK hh,fun r hr =>
    (budget_nonneg hs he hK hh r).trans ((finite_budget hν).le hr)⟩

theorem paid (hν : IsFreeBoundaryState betaChi ν) (h : FlatPrice (entropy ν)) :
    Absorbed (entropy ν) (future (budget (entropy ν))) := by
  obtain ⟨_,hc,_,hd,h⟩ := h
  obtain ⟨hm,hv⟩ := budget_order hν
  exact one hν hc hd hv ((finite_budget hν).mono hm) h

theorem reserved (hν : IsFreeBoundaryState betaChi ν) (h : FlatPrice (entropy ν)) :
    FiniteWeight (peak (entropy ν)) ∧
      ∀ δ > (0:ℝ), ∃ K ≥ (0:ℝ), ∀ r > (0:ℝ),
        future (peak (entropy ν)) r ≤ K + δ * future (budget (entropy ν)) r :=
  ⟨(paid hν h).finite (finite_budget hν) (budget_order hν).1,
    (paid hν h).weighted (finite_budget hν) (budget_order hν).1⟩

theorem bound (hν : IsFreeBoundaryState betaChi ν) (hr : Recurrence (entropy ν)) :
    ∃ A ≥ (0:ℝ), ∀ r > (0:ℝ), budget (entropy ν) r ≤ A := by
  obtain ⟨_,hK,hg⟩ := log_bound hν
  exact uniform hK hg hr

theorem pressure (hν : IsFreeBoundaryState betaChi ν) (hr : Recurrence (entropy ν)) :
    ∃ K ≥ (0:ℝ), ∀ r > (0:ℝ),
      r^2 * TwoSided.pressure (entropy ν) (Step.halfDisk r) 0 ≤ K := by
  obtain ⟨_,_,hc,_,hw⟩ := Prior.rectangle
  have hs := Plane.strip hν
  have he := Probe.Straight.Side.exterior hν
  obtain ⟨_,hK,hh⟩ := Radial.half_bound (Plane.box hν) hs he hc hw
  obtain ⟨A,ha,ha'⟩ := bound hν hr
  exact ⟨4*A,by positivity,fun r h => (budget_half hs he hK hh h).trans
    (mul_le_mul_of_nonneg_left (ha' r h) (by norm_num))⟩

theorem arm_bound (hν : IsFreeBoundaryState betaChi ν) (h : FlatPrice (entropy ν))
    (hr : Recurrence (entropy ν)) :
    ∃ K ≥ (0:ℝ), ∀ r > (0:ℝ), excess (entropy ν) r (8*r) ≤ K := by
  obtain ⟨A,ha,ha'⟩ := bound hν hr
  obtain ⟨K,hK,hK'⟩ := paid hν h 1 one_pos
  refine ⟨K+A,add_nonneg hK ha,fun r hp => ?_⟩
  simpa only [one_mul] using (hK' r hp).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (future_le ha ha' hp) zero_le_one))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse.Bootstrap
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Spread
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Depletion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Reduction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! # A single first-contact criterion for all wired second harmonics

The ordinary two-spin estimate and the one-arm estimate on depleted
graphs both refer to the critical model in its original lattice units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair

open MeasureTheory Finset StatisticalMechanics
open StatisticalMechanics.PhaseDiagram Filter
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos axial axial_pos)
open NonGaussian.Qualification (amplitude amplitude_pos)
open NonGaussian.Bridge (freeGraph response)
open Thermal.Ring (identify)
open Thermal.Ring.Patch (oneRoot root fixed)
open Thermal.Length.Weak (left mem_left sample)
open Thermal.Length.Arrival (four)
open Thermal.Exclusion.Wall.Response.Vector (outside outside_iff)
open Plan.Scale

variable {ν : State} {α C : ℝ} {a : ℕ} {D : ℝ}

theorem two_point (h : Growth ν α C) : ∃ A : ℝ, 0 < A ∧ TwoPoint ν A :=
  Spread.uniform h

theorem of_contact (h : Growth ν α C) (ha : 2 ≤ a) (hD : 0 < D) (hc : Contact.Cost a D) :
    ∃ H : ℝ, 0 < H ∧ ∀ (o : Site) (s d : ℕ), 1 ≤ s → s ≤ d → Relay.SecondRate ν o s d H := by
  obtain ⟨K,hK,hr⟩ := relative_arm h Current.bounded_twist
  exact of_mixed h Current.bounded_twist (two_point h)
    ⟨a,ha,D,hD,Contact.bound h.free hK hr hD hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair
end

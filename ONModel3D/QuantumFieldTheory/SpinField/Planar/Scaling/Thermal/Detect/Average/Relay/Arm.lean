module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Fact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Row
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Probe.Arm
import Mathlib.Tactic.FieldSimp

/-! A uniform lower bound on the aligned response in the original
lattice, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Relay

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Trial Scaling.Equator.Window.Ramp.Budget.Trial.Relay

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics PhaseDiagram Finset
open NonGaussian (twoPoint boxSum)
open NonGaussian.Threshold (axial twoPoint_nonneg)
open Thermal.Dose (pair arm)
open scoped InnerProductSpace

variable {μ ν : ProbabilityMeasure (SpinConfiguration 2)} {F Λ : Finset Site}
    {r l : ℕ} {a : ℝ}

theorem PairBound.full (hν : Row β ν) (F : Finset Site) :
    PairBound ν ν F :=
  fun x _ y _ => (PhaseDiagram.integral_spin_inner_eq hν.stationary
    x y).le

theorem PairBound.square (h : PairBound μ ν F) (hν : Row β ν)
    (hs : ∀ x ∈ F, ∀ y ∈ F, y - x ∈ box l) (a : ℝ) :
    (∫ σ, ‖reading F a σ‖ ^ 2 ∂μ.toMeasure) ≤ a ^ 2 * NonGaussian.boxSum ν l / F.card := by
  have hr (x : Site) (hx : x ∈ F) : ∑ y ∈ F, Dose.pair μ x y ≤ NonGaussian.boxSum ν l := by
    refine Finset.sum_le_sum_of_injOn (fun y => y - x)
      (fun _ _ _ _ e => sub_left_inj.mp e) ?_ (h x hx) (fun _ _ _ => hν.twoPoint_nonneg _)
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    exact hs x hx y hy
  rw [reading_square]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum hr) (sq_nonneg _)).trans_eq ?_
  rw [sum_const, nsmul_eq_mul]
  rcases eq_or_ne (F.card : ℝ) 0 with hz | hz
  · simp [hz]
  field_simp

theorem aligned_lower (hν : Row β ν) (c : Site) (hr : 1 ≤ r)
    (hF : F ⊆ move c (box r)) (hn : F.Nonempty) (ha : 0 ≤ a) :
    a * (Real.sqrt (NonGaussian.Threshold.axial ν (8 * r)) / 2) ≤
      alignedMean β (move c (box r)) (reading F a) := by
  rw [hν.state]
  exact Infrared.Panel.White.Probe.aligned_lower ⟨β,hν.band⟩ c hr hF hn ha

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Relay
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Ramp

/-! Clearance required of the measured cuts. Only the side nearest
the old corner needs control of the graph on a short interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump

structure BaseClear (s L W : ℝ) (A C T : Set ℂ) : Prop where
  pos : 0 < s
  small : s ≤ L/16
  width : 4*s ≤ W
  length : W ≤ 6*L
  box : ∀ z ∈ A ∪ C, 0 < z.re ∧ z.re < W ∧ |z.im| ≤ 8*L
  high : ∀ z ∈ A, -(3*L/2) ≤ z.im
  core : ∀ z : ℂ, 0 < z.re → z.re < W → -(2*L) < z.im → z.im < -(3*L/2) → z ∈ C
  deep : ∀ z ∈ T, z.im ≤ -(2*L)
  ac : Disjoint A C
  tc : Disjoint T C

structure WallClear (s L W t y : ℝ) (A C T : Set ℂ) : Prop where
  pos : 0 < s
  short : 8*s ≤ t
  small : t ≤ L/8
  width : 4*s ≤ W
  length : W ≤ 6*L
  height : |y| ≤ L
  box : ∀ z ∈ A ∪ C, 0 < z.re ∧ z.re < W ∧ |z.im| ≤ 8*L
  high : ∀ z ∈ A, -(3*L/2) ≤ z.im
  low : ∀ z ∈ A ∪ C, z.re ≤ 2*s → z.im ≤ y + t/4
  tip : ∀ z ∈ A, z.re ≤ 2*s → y - t/4 ≤ z.im
  core : ∀ z : ℂ, 0 < z.re → z.re < W → -(2*L) < z.im →
    z.im < -(3*L/2) ∨ (z.re ≤ 2*s ∧ z.im < y - t/4) → z ∈ C
  far : ∀ z ∈ T, z.re ≤ 0 ∧ (t ≤ |z.re| ∨ t ≤ |z.im-y|)
  ac : Disjoint A C
  tc : Disjoint T C

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder
end

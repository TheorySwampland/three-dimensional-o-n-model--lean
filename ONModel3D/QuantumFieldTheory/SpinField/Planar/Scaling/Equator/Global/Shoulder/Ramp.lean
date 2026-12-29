module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.SlitWide

/-! A horizontal segment from the left wall, a vertical drop, and a
second horizontal segment reaching the right wall. Taking equal heights
gives the straight cut used when the bottom moves. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump

def face (s a b : ℝ) (z : ℂ) :=
  min (z.im - b) (max (z.re - s) (z.im - a))

structure Ramp (s R W a b : ℝ) (A C T : Set ℂ) : Prop where
  pos : 0 < s
  width : 4*s ≤ W
  drop : b ≤ a
  extent : ∀ z ∈ A ∪ C, ‖z‖ ≤ 100*R
  walls : ∀ z ∈ A ∪ C, 0 < z.re ∧ z.re < W
  high : ∀ z ∈ A, s/8 ≤ face s a b z
  core : ∀ z : ℂ, 0 < z.re → z.re < W → |face s a b z| ≤ s/8 → z ∈ C
  clear : ∀ x ∈ A ∪ C, -(s/8) ≤ face s a b x → ∀ y ∈ T, s/8 ≤ ‖x-y‖
  ports : ∀ y ∈ T, s/8 ≤ ‖y-⟨0,a⟩‖ ∧ s/8 ≤ ‖y-⟨W,b⟩‖
  ac : Disjoint A C
  tc : Disjoint T C

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder
end

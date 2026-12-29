module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Definition

/-! Geometric certificates for a slit with two endpoints. The auxiliary
regions are used only inside pointwise finite-volume inequalities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim

open Filter MeasureTheory Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot Arm.Slot.Step.Jump

def ρ : ℝ := 1/1000000

def gap (q s : ℝ) : ℝ := q*ρ*s/8

structure Port (s : ℝ) (A C T : Set ℂ) where
  p : ℂ
  e : ℂ
  unit : ‖e‖ = 1
  localC : ∀ z : ℂ, ‖z-p‖ < 2*ρ*s → (z ∈ C ↔ 0 < ((z-p)*e).im)
  localAT : ∀ z : ℂ, ‖z-p‖ < 2*ρ*s → z ∉ A ∪ T

def Apart (d : ℝ) (P Q : Set ℂ) : Prop :=
  ∀ x ∈ P, ∀ y ∈ Q, d ≤ ‖x-y‖

structure SlitData (q s : ℝ) (A C T : Set ℂ) where
  W : Set ℂ
  K : Set ℂ
  o : ℂ
  left : Port s A C T
  right : Port s A C T
  span : 6*ρ*s ≤ ‖left.p-right.p‖
  hW : W ⊆ C
  hK : K ⊆ C \ W
  hAT : Disjoint A T
  hAC : Disjoint A C
  hTC : Disjoint T C
  extent : ∀ x ∈ A ∪ K ∪ W, ‖x-o‖ ≤ 100*s
  split : Apart (gap q s/1000) (A ∪ K) (T ∪ ((C \ W) \ K))
  guard : Apart (gap q s/1000) W (A ∪ T)
  far : ∀ x ∈ W, gap q s ≤ ‖x-left.p‖ → gap q s ≤ ‖x-right.p‖ →
    ∀ y ∉ T ∪ C, gap q s/1000 ≤ ‖x-y‖

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.SlitData

/-! Two scales for the straight ends and the diameter of the observed part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim

open Filter MeasureTheory Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot Arm.Slot.Step.Jump

structure SlitWide (q s R : ℝ) (A C T : Set ℂ) where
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
  extent : ∀ x ∈ A ∪ K ∪ W, ‖x-o‖ ≤ 100*R
  split : Apart (gap q s/1000) (A ∪ K) (T ∪ ((C \ W) \ K))
  guard : Apart (gap q s/1000) W (A ∪ T)
  far : ∀ x ∈ W, gap q s ≤ ‖x-left.p‖ → gap q s ≤ ‖x-right.p‖ →
    ∀ y ∉ T ∪ C, gap q s/1000 ≤ ‖x-y‖

def SlitData.wide {q s : ℝ} {A C T : Set ℂ} (l : SlitData q s A C T) :
    SlitWide q s s A C T :=
  ⟨l.W,l.K,l.o,l.left,l.right,l.span,l.hW,l.hK,l.hAT,l.hAC,l.hTC,l.extent,l.split,l.guard,l.far⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim
end

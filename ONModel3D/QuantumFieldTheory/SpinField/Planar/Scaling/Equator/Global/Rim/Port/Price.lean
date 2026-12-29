module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Port.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Compare

/-! The condition may already contain part of the larger test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim

open Filter MeasureTheory Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot Arm.Slot.Step.Jump

namespace Chart

variable {S : Finset Sweep.Site → ℝ} {φ : ℂ → ℂ} {r h : ℝ} {A J Y : Set ℂ}

theorem charge_le (hs : Submodular S) (he : ExteriorMonotone S)
    (ht : TranslationInvariant S) (hp : Front.Rigid φ)
    (ha : Sweep.Window A) (hj : Sweep.Window J) (hy : Sweep.Window Y)
    (hay : Disjoint A Y) (hjy : Disjoint J Y)
    (hY : Y ⊆ lip φ r h) (hAP : Disjoint A (lip φ r h)) (hA : Disjoint A (low φ r))
    (hJ : Disjoint J (low φ r)) (hH : high φ r h ⊆ J) :
    charge S A J Y ≤ G S r (r/8) h := by
  have hP := window_lip hp r h
  have hB := window_low hp r
  have hH' := window_high hp r h
  have hL := (hP.union hB).sdiff ((hj.union hy).union ha)
  have hq := lip_low φ r h
  rw [charge_symm]
  refine (Arm.Buffer.upper hs he hy hj hL hj ha (Subset.refl _) (by grind)
    (by grind)).trans ?_
  apply le_trans _ (price ht hp r h).le
  exact Step.compare hs he hy hP hj hL hH' hB hjy.symm (by grind) (by grind)
    (lip_high ..) hq hY (by grind) hH (by grind)

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim
end

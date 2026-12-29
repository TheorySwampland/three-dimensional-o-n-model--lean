module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Move.Telescope

/-! Transport of bounded measurable tests and their one-sided costs. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Move

open MeasureTheory Set Filter
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump
open Arm.Slot (charge charge_eq)

theorem preimage_window {q : ℂ → ℂ} (hq : Front.Rigid q) {A : Set ℂ} (ha : Sweep.Window A) :
    Sweep.Window (q ⁻¹' A) := by
  obtain ⟨v,u,hu⟩ := hq
  rw [funext hu]
  refine ⟨ha.measurable.preimage (measurable_const.add (rotation u).continuous.measurable),?_⟩
  obtain ⟨N,hN⟩ := ha.bounded.exists_norm_le
  refine isBounded_iff_forall_norm_le.mpr ⟨N + ‖v‖,?_⟩
  intro z hz
  have h₁ := norm_sub_le (v + rotation u z) v
  rw [add_sub_cancel_left,LinearIsometryEquiv.norm_map] at h₁
  exact h₁.trans (add_le_add (hN _ hz) le_rfl)


variable {S : Finset Sweep.Site → ℝ} {p : ℂ → ℂ} {E C : Set ℂ}

theorem gain_pull (ht : TranslationInvariant S) (hp : Front.Rigid p)
    (he : Sweep.Window E) (hc : Sweep.Window C) :
    gain S (p ⁻¹' E) (p ⁻¹' C) = gain S E C :=
  gain_congr ht hp (preimage_window hp he) (preimage_window hp hc) he hc
    (.of_forall fun _ => Iff.rfl) (.of_forall fun _ => Iff.rfl)

theorem rigid_id : Front.Rigid id := by
  exact ⟨0,1,fun z => by simp⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Move
end

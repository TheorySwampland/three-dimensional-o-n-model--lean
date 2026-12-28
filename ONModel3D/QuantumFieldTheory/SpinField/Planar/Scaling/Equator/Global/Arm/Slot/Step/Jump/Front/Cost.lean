module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Front.Section

/-! # The sampled test as a pair of finite sweeps

The two rigid maps put the upper and lower sides into the
same strip coordinates. Their advances have opposite signs after
reversing both axes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Front

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

variable {d : Side} {p : Pole} {c C D : ℝ}

variable {R e x y t u : ℝ} {F : Frame} {g : ℝ → ℝ}

theorem value_eq (ht : TranslationInvariant S) (h : Test F) (hu : 8*F.R ≤ u) :
    Depth.value S F u = change S F.R F.e (graph F) u +
      change S F.R F.e (turn (graph F)) u := by
  have hg := simple h
  have hm := h.regular.measurable
  have hw := F.window_band hm
  have hl := (F.window_lower hm).union (Depth.extra_window F u)
  have hk := (F.window_upper hm).union (Depth.extra_window (Depth.reverse F) u)
  have hq := rigid F
  unfold Depth.value price change sectionCost Flux.cost
  congr 1
  · exact congrArg₂ (· - ·)
      (hq.average ht (window_cut F.R hg.measurable F.e u) (hw.union hl)
        ((safe h).mono (fun _ hz => lower_after h hu hz)))
      (hq.average ht (window_cut F.R hg.measurable (-F.e) u) hl
        ((safe h).mono (fun _ hz => lower_before h hu hz)))
  exact congrArg₂ (· - ·)
    (hq.negative.average ht (window_cut F.R hg.turn.measurable F.e u) (hw.union hk)
      ((safe h).mono (fun _ hz => upper_after h hu hz)))
    (hq.negative.average ht (window_cut F.R hg.turn.measurable (-F.e) u) hk
      ((safe h).mono (fun _ hz => upper_before h hu hz)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Front
end

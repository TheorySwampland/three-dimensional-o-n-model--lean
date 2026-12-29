module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Pose.Definition

/-! The lower arm exhausts the limiting open arm as its slope decreases
from the right. The upper contact stays at a fixed complex point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Pose

open MeasureTheory Filter Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided

variable {S : Finset Sweep.Site → ℝ} {M b N t A r l : ℝ}

open Incidence
open scoped Topology

theorem right (hs : StripEntropy S M) {f : ℝ → ℝ} (hf : Measurable f)
    (T H r : ℝ) (z : ℂ) (m : ℝ) :
    Tendsto (fun c : ℝ => inside S (J T H c r f) z) (𝓝[≥] m)
      (𝓝 (inside S (J T H m r f) z)) := by
  refine tendsto_inside hs.submod hs.site (fun i => measurable_J _ _ _ _ hf) ?_ ?_ _
  · filter_upwards [self_mem_nhdsWithin] with c (hc : m ≤ c)
    refine Set.union_subset_union ?_ (Subset.refl _)
    intro w hw
    exact ⟨hw.1,hw.2.1,lt_of_le_of_lt (sub_le_sub_left
      (mul_le_mul_of_nonpos_right hc hw.2.1.le) _) hw.2.2⟩
  intro w hw
  rcases hw with hw|hw
  · have hm : Continuous (fun c : ℝ => -r-c*w.im) := by fun_prop
    filter_upwards [(hm.continuousWithinAt (x := m) (s := Ici m)).tendsto.eventually
      (gt_mem_nhds hw.2.2)] with c hc
    exact .inl ⟨hw.1,hw.2.1,hc⟩
  exact Eventually.of_forall fun _ => .inr hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Pose
end

module

public import UniqueCFT.Entropy.SweepSample

/-! Open windows with closure inclusion along the radius ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical

open Set UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

structure Nested (A : ℝ → Set ℂ) : Prop where
  opened : ∀ {κ : ℝ}, κ ∈ Ioo (1:ℝ) 2 → IsOpen (A κ)
  window : ∀ {κ : ℝ}, κ ∈ Ioo (1:ℝ) 2 → Sweep.Window (A κ)
  inside : ∀ {s κ : ℝ}, s ∈ Ioo (1:ℝ) 2 → κ ∈ Ioo (1:ℝ) 2 → s < κ →
    closure (A κ) ⊆ A s

variable {A B : ℝ → Set ℂ}

theorem Nested.inter (ha : Nested A) (hb : Nested B) : Nested (fun κ => A κ ∩ B κ) where
  opened h := (ha.opened h).inter (hb.opened h)
  window h := (ha.window h).inter (hb.window h)
  inside hs hκ h := fun _ hz =>
    ⟨ha.inside hs hκ h (closure_mono inter_subset_left hz),
      hb.inside hs hκ h (closure_mono inter_subset_right hz)⟩

theorem Nested.union (ha : Nested A) (hb : Nested B) : Nested (fun κ => A κ ∪ B κ) where
  opened h := (ha.opened h).union (hb.opened h)
  window h := (ha.window h).union (hb.window h)
  inside hs hκ h := by
    rw [closure_union]
    exact union_subset_union (ha.inside hs hκ h) (hb.inside hs hκ h)

theorem Nested.rotate (h : Nested A) (a : Circle) :
    Nested (fun κ => rotation a ⁻¹' A κ) where
  opened hκ := (h.opened hκ).preimage (rotation a).continuous
  window hκ := by
    have hw := h.window hκ
    refine ⟨hw.measurable.preimage (rotation a).continuous.measurable, ?_⟩
    obtain ⟨C,hC⟩ := hw.bounded.exists_norm_le
    refine isBounded_iff_forall_norm_le.mpr ⟨C, fun z hz => ?_⟩
    simpa only [LinearIsometryEquiv.norm_map] using hC (rotation a z) hz
  inside hs hκ hlt := fun _ hz =>
    h.inside hs hκ hlt ((rotation a).continuous.closure_preimage_subset _ hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical
end

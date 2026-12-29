module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Definition
public import Mathlib.Topology.MetricSpace.Isometry

/-! Transport the compact patch germs, and then the two stages of the
footprint, along a common motion of the plane and the field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint

open MeasureTheory Set Metric QFTInfra.Foundation Critical
open Recovery.Strong.Magnetic (info info_mono)

abbrev Preserves (φ : Field 2 → Field 2) (μ ν : FieldLaw 2) :=
  MeasurePreserving φ μ.toMeasure ν.toMeasure

variable {μ ν : FieldLaw 2} {m m' : MeasurableSpace (Field 2)} {φ : Field 2 → Field 2}
    {F : Point 2 ≃ₜ Point 2} {g : ℂ ≃ᵢ ℂ}

theorem measurable_completed (hφ : Preserves φ μ ν)
    (hm : Measurable[m,m'] φ) : Measurable[completed μ m,completed ν m'] φ := by
  let _ : MeasurableSpace (Field 2) := ambient
  rintro A ⟨⟨B,hB,hAB⟩,hA⟩
  exact ⟨⟨φ ⁻¹' B,hm hB,hφ.quasiMeasurePreserving.ae hAB⟩,hφ.measurable hA⟩

theorem lift_symm (h : ∀ z, F (planeLift z) = planeLift (g z)) (z : ℂ) :
    F.symm (planeLift z) = planeLift (g.symm z) := by
  apply F.injective
  rw [F.apply_symm_apply,h,g.apply_symm_apply]

private theorem preimage_neighborhood (hu : UniformContinuous F.symm)
    (h : ∀ z, F (planeLift z) = planeLift (g z)) (K : Set ℂ) {ε : ℝ} (he : 0 < ε) :
    ∃ d > 0, F ⁻¹' thickening d (planeLift '' K) ⊆ thickening ε (planeLift '' (g ⁻¹' K)) := by
  obtain ⟨d,hd,hc⟩ := Metric.uniformContinuous_iff.mp hu ε he
  refine ⟨d,hd,fun x hx => ?_⟩
  obtain ⟨_,⟨z,hz,rfl⟩,hclose⟩ := mem_thickening_iff.mp hx
  have hdist := hc hclose
  rw [F.symm_apply_apply,lift_symm h] at hdist
  exact mem_thickening_iff.mpr ⟨planeLift (g.symm z),
    ⟨g.symm z,by simpa only [mem_preimage,g.apply_symm_apply] using hz,rfl⟩,hdist⟩

theorem measurable_raw_patch (hu : UniformContinuous F.symm)
    (h : ∀ z, F (planeLift z) = planeLift (g z))
    (hm : ∀ W, Measurable[info (F ⁻¹' W),info W] φ) (K : Set ℂ) :
    Measurable[Separation.Boundary.germ (planeLift '' (g ⁻¹' K)),
      Separation.Boundary.germ (planeLift '' K)] φ := by
  apply Measurable.of_comap_le
  refine le_iInf fun ε => le_iInf fun he => ?_
  obtain ⟨d,hd,hsub⟩ := preimage_neighborhood hu h K he
  exact (MeasurableSpace.comap_mono (Separation.Boundary.germ_le hd)).trans
    ((hm _).comap_le.trans (info_mono hsub))

theorem measurable_patch (hu : UniformContinuous F.symm)
    (h : ∀ z, F (planeLift z) = planeLift (g z))
    (hm : ∀ W, Measurable[info (F ⁻¹' W),info W] φ)
    (hφ : Preserves φ μ ν) (K : Set ℂ) :
    Measurable[patchGerm μ (g ⁻¹' K),patchGerm ν K] φ :=
  measurable_completed hφ (measurable_raw_patch hu h hm K)

theorem measurable_small (hu : UniformContinuous F.symm)
    (h : ∀ z, F (planeLift z) = planeLift (g z))
    (hm : ∀ W, Measurable[info (F ⁻¹' W),info W] φ)
    (hφ : Preserves φ μ ν) (V : Set ℂ) (ρ : ℝ) :
    Measurable[small μ (g ⁻¹' V) ρ,small ν V ρ] φ := by
  apply Measurable.of_comap_le
  rw [small,MeasurableSpace.comap_iSup]
  refine iSup_le fun K => ?_
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun hK => (measurable_patch hu h hm hφ K).comap_le.trans ?_
  exact patch_le_small (g.toHomeomorph.isCompact_preimage.mpr hK.1) (preimage_mono hK.2.1)
    (by rw [g.diam_preimage]; exact hK.2.2)

theorem measurable_J0 (hu : UniformContinuous F.symm)
    (h : ∀ z, F (planeLift z) = planeLift (g z))
    (hm : ∀ W, Measurable[info (F ⁻¹' W),info W] φ)
    (hφ : Preserves φ μ ν) (V : Set ℂ) :
    Measurable[J0 μ (g ⁻¹' V),J0 ν V] φ := by
  apply Measurable.of_comap_le
  refine le_iInf fun ρ => le_iInf fun hρ => ?_
  exact (MeasurableSpace.comap_mono (J0_le_small hρ)).trans (measurable_small hu h hm hφ V ρ).comap_le

theorem measurable_J (hu : UniformContinuous F.symm)
    (h : ∀ z, F (planeLift z) = planeLift (g z))
    (hm : ∀ W, Measurable[info (F ⁻¹' W),info W] φ)
    (hφ : Preserves φ μ ν) (E : Set ℂ) :
    Measurable[J μ (g ⁻¹' E),J ν E] φ := by
  apply Measurable.of_comap_le
  rw [J,MeasurableSpace.comap_iSup]
  refine iSup_le fun V => ?_
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun hV => (measurable_J0 hu h hm hφ V).comap_le.trans ?_
  refine J0_le_J (hV.1.preimage g.continuous) ?_ ?_
  · change IsCompact (closure (g.toHomeomorph ⁻¹' V))
    rw [← g.toHomeomorph.preimage_closure]
    exact g.toHomeomorph.isCompact_preimage.mpr hV.2.1
  · change closure (g.toHomeomorph ⁻¹' V) ⊆ g.toHomeomorph ⁻¹' E
    rw [← g.toHomeomorph.preimage_closure]
    exact preimage_mono hV.2.2

theorem comap_J_eq {φ : Field 2 ≃ Field 2} (hu : UniformContinuous F)
    (hv : UniformContinuous F.symm) (h : ∀ z, F (planeLift z) = planeLift (g z))
    (hm : ∀ W, Measurable[info (F ⁻¹' W),info W] φ)
    (hn : ∀ W, Measurable[info (F.symm ⁻¹' W),info W] φ.symm)
    (hφ : Preserves φ μ ν) (hψ : Preserves φ.symm ν μ) (E : Set ℂ) :
    (J ν E).comap φ = J μ (g ⁻¹' E) := by
  refine le_antisymm (measurable_J hv h hm hφ E).comap_le ?_
  have hb := (measurable_J (F := F.symm) (g := g.symm) (by simpa using hu)
    (lift_symm h) hn hψ (g ⁻¹' E)).comap_le
  rw [show g.symm ⁻¹' (g ⁻¹' E) = E by ext z; simp] at hb
  have hc := MeasurableSpace.comap_mono (g := (φ : Field 2 → Field 2)) hb
  rwa [MeasurableSpace.comap_comp,
    show (φ.symm : Field 2 → Field 2) ∘ φ = id by funext x; exact φ.symm_apply_apply x,
    MeasurableSpace.comap_id] at hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint
end

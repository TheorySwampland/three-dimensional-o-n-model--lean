module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Interior

/-! Square patches suffice for the interior inclusion of the footprint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint

open Filter MeasureTheory Set Metric QFTInfra.Foundation Critical
open Recovery.Strong.Magnetic (info record)
open scoped Topology

private theorem info_empty : info (∅ : Set (Point 2)) = ⊥ := by
  have hz : record (∅ : Set (Point 2)) = fun _ => 0 := by
    funext ω f
    have hf : f.val = 0 := by
      apply SchwartzMap.ext
      intro x
      by_contra h
      exact f.property.2 (subset_tsupport _ (Function.mem_support.mpr h))
    simp only [record,hf,map_zero,Pi.zero_apply]
  refine le_antisymm ?_ bot_le
  change MeasurableSpace.comap (record (∅ : Set (Point 2))) _ ≤ ⊥
  rw [hz]
  exact measurable_const.comap_le

theorem patch_empty (μ : FieldLaw 2) : patchGerm μ ∅ = completed μ ⊥ := by
  have h : Separation.Boundary.germ (planeLift '' (∅ : Set ℂ)) = ⊥ := by
    refine le_antisymm ((Separation.Boundary.germ_le (show (0:ℝ) < 1 from zero_lt_one)).trans_eq ?_) bot_le
    rw [image_empty,thickening_empty,info_empty]
  rw [patchGerm,h]

theorem J0_eq_iInf (μ : FieldLaw 2) (V : Set ℂ) {r : ℕ → ℝ}
    (hp : ∀ n, 0 < r n) (hr : Tendsto r atTop (𝓝 0)) : J0 μ V = ⨅ n, small μ V (r n) := by
  refine le_antisymm (le_iInf fun n => J0_le_small (hp n)) (le_iInf fun ρ => le_iInf fun hρ => ?_)
  obtain ⟨n,hn⟩ := (hr.eventually_lt_const hρ).exists
  exact iInf_le_of_le n (small_mono Subset.rfl hn.le)

/-- If a record reads each closed interior square, it reads the entire footprint. -/
theorem J_le_of_square {μ : FieldLaw 2} {E : Set ℂ} {m : MeasurableSpace (Field 2)}
    (hE : IsOpen E) (hnull : completed μ ⊥ ≤ m)
    (h : ∀ z δ, 0 < δ → square z δ ⊆ E → patchGerm μ (square z δ) ≤ m) : J μ E ≤ m := by
  apply J_le_of_small
  intro V _ hc hVE
  obtain ⟨δ,hδ,hs⟩ := exists_small_square hc hE hVE
  refine ⟨δ,hδ,fun K hK hKV hd => ?_⟩
  rcases K.eq_empty_or_nonempty with he | hn
  · simpa only [he,patch_empty] using hnull
  obtain ⟨z,_,hKz,hzE⟩ := hs K hK hKV hn hd
  exact (patch_mono hKz).trans (h z δ hδ hzE)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint
end

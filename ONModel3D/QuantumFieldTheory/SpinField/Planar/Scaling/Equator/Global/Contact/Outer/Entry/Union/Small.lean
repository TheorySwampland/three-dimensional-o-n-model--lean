module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Union.Gap

/-! A compact patch below the separation width lies in one component.
An open part compactly contained in the union splits into interior
regions of the two components. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry.Union

open Critical Metric Set
open Recovery.Plane.Footprint
open Recovery.Strong.Magnetic (info info_mono)

theorem planar_gap {U V : Set ℂ} (hu : IsCompact (closure U))
    (hd : Disjoint (closure U) (closure V)) :
    ∃ d > 0, ∀ x ∈ U, ∀ y ∈ V, d ≤ dist x y := by
  have ht : closure U ⊆ (closure V)ᶜ := fun _ hx hy => disjoint_left.mp hd hx hy
  obtain ⟨d,hd',hb⟩ := hu.exists_cthickening_subset_open isClosed_closure.isOpen_compl ht
  refine ⟨d,hd',fun x hx y hy => le_of_not_gt fun h => ?_⟩
  exact hb (mem_cthickening_of_dist_le _ _ _ _ (subset_closure hx)
    ((dist_comm y x).trans_le h.le)) (subset_closure hy)

theorem small_union (μ : FieldLaw 2) {U V : Set ℂ} {d e : ℝ} (he : e ≤ d)
    (hd : ∀ x ∈ U, ∀ y ∈ V, d ≤ dist x y) :
    small μ (U ∪ V) e = small μ U e ⊔ small μ V e := by
  refine le_antisymm ?_ (sup_le (small_mono subset_union_left le_rfl)
    (small_mono subset_union_right le_rfl))
  refine iSup_le fun K => iSup_le fun hk => ?_
  obtain ⟨hc,hK,hdiam⟩ := hk
  by_cases hU : K ⊆ U
  · exact (patch_le_small hc hU hdiam).trans le_sup_left
  obtain ⟨x,hx,hxu⟩ := not_subset.mp hU
  have hxv := (hK hx).resolve_left hxu
  refine (patch_le_small hc (show K ⊆ V from ?_) hdiam).trans le_sup_right
  intro y hy
  rcases hK hy with hyu | hyv
  · exact (not_le_of_gt (hdiam.trans_le he)
      ((hd y hyu x hxv).trans (dist_le_diam_of_mem hc.isBounded hy hx))).elim
  · exact hyv

theorem interior_parts {U V W : Set ℂ} (hu : IsOpen U) (hv : IsOpen V) (hw : IsOpen W)
    (hc : IsCompact (closure W)) (hwuv : closure W ⊆ U ∪ V)
    (hd : Disjoint (closure U) (closure V)) :
    W = (W ∩ U) ∪ (W ∩ V) ∧
      (IsOpen (W ∩ U) ∧ IsCompact (closure (W ∩ U)) ∧ closure (W ∩ U) ⊆ U) ∧
      (IsOpen (W ∩ V) ∧ IsCompact (closure (W ∩ V)) ∧ closure (W ∩ V) ⊆ V) := by
  have hw' : W ⊆ U ∪ V := subset_closure.trans hwuv
  refine ⟨subset_antisymm (fun x hx => (hw' hx).elim
    (fun h => .inl ⟨hx,h⟩) (fun h => .inr ⟨hx,h⟩))
    (union_subset inter_subset_left inter_subset_left),
    ⟨hw.inter hu,hc.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left),?_⟩,
    ⟨hw.inter hv,hc.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left),?_⟩⟩
  · intro x hx
    exact (hwuv (closure_mono inter_subset_left hx)).resolve_right fun hxv =>
      disjoint_left.mp hd (closure_mono inter_subset_right hx) (subset_closure hxv)
  · intro x hx
    exact (hwuv (closure_mono inter_subset_left hx)).resolve_left fun hxu =>
      disjoint_left.mp hd (subset_closure hxu) (closure_mono inter_subset_right hx)

theorem small_le_neighborhood (μ : FieldLaw 2) {U V : Set ℂ} (hUV : U ⊆ V)
    {e : ℝ} (he : 0 < e) (d : ℝ) :
    small μ U d ≤ completed μ (info (neighborhood V e)) := by
  refine iSup_le fun K => iSup_le fun hK => completed_mono ?_
  exact (Recovery.Separation.Boundary.germ_le he).trans (info_mono
    (thickening_subset_of_subset e (image_mono (hK.2.1.trans (hUV.trans subset_closure)))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry.Union
end

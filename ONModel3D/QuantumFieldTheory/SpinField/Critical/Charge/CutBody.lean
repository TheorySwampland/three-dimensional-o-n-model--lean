module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Halfspace

/-! Positive-volume compact convex bodies and strict increase of the
volume between two cuts whose opposite tails have positive volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} {v : E} {b : ℝ} {f : E → ℝ}

structure Body (K : Set E) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  positive : 0 < volume.real K

theorem Body.nonempty (hk : Body K) : K.Nonempty := by
  by_contra! h
  simpa [h] using hk.positive

theorem Body.interior_nonempty (hk : Body K) : (interior K).Nonempty := by
  by_contra! h
  have he : K ⊆ frontier K :=
    fun x hx => ⟨subset_closure hx,by rw [h]; exact Set.notMem_empty _⟩
  have h0 := measure_mono_null he (hk.convex.addHaar_frontier volume)
  exact hk.positive.ne' ((measureReal_eq_zero_iff hk.compact.measure_lt_top.ne).mpr h0)

theorem Body.cut_body (hk : Body K) (hp : 0 < volume.real (cut K v b)) : Body (cut K v b) :=
  ⟨compact_cut hk.compact _ _,convex_cut hk.convex _ _,hp⟩

theorem Body.cut_mono (hk : Body K) (v : E) :
    Monotone (fun b => volume.real (cut K v b)) := by
  intro a b hab
  exact measureReal_mono (fun _ hx => ⟨hx.1,le_trans hx.2 hab⟩)
    (compact_cut hk.compact _ _).measure_lt_top.ne

theorem Body.strip_nonempty (hk : Body K) {a : ℝ} (hab : a < b)
    (hl : 0 < volume.real (cut K v a)) (hr : 0 < volume.real (cut K (-v) (-b))) :
    (interior K ∩ {x | a < ⟪v,x⟫_ℝ ∧ ⟪v,x⟫_ℝ < b}).Nonempty := by
  obtain ⟨x,hx⟩ := (hk.cut_body hl).interior_nonempty
  obtain ⟨y,hy⟩ := (hk.cut_body hr).interior_nonempty
  have hx' : ⟪v,x⟫_ℝ ≤ a := (interior_subset hx).2
  have hy' : b ≤ ⟪v,y⟫_ℝ := ((mem_cut_neg _).mp (interior_subset hy)).2
  have hv := (hk.convex.interior.linear_image (innerSL ℝ v).toLinearMap).ordConnected
  obtain ⟨c,hc,hc'⟩ := exists_between hab
  have hm : c ∈ (innerSL ℝ v).toLinearMap '' interior K :=
    hv.out ⟨x,interior_mono inter_subset_left hx,rfl⟩
      ⟨y,interior_mono inter_subset_left hy,rfl⟩ ⟨hx'.trans hc.le,hc'.le.trans hy'⟩
  obtain ⟨z,hz,rfl⟩ := hm
  exact ⟨z,hz,hc,hc'⟩

theorem Body.strict_cut (hk : Body K) {a : ℝ} (hab : a < b)
    (hl : 0 < volume.real (cut K v a)) (hr : 0 < volume.real (cut K (-v) (-b))) :
    volume.real (cut K v a) < volume.real (cut K v b) := by
  let S := interior K ∩ {x | a < ⟪v,x⟫_ℝ ∧ ⟪v,x⟫_ℝ < b}
  have ho : IsOpen S := isOpen_interior.inter
    ((isOpen_lt continuous_const (innerSL ℝ v).continuous).inter
     (isOpen_lt (innerSL ℝ v).continuous continuous_const))
  have hs : S ⊆ cut K v b := fun _ hx => ⟨interior_subset hx.1,hx.2.2.le⟩
  have hd : Disjoint (cut K v a) S :=
    Set.disjoint_left.mpr fun _ hx hy => hy.2.1.not_ge hx.2
  have ht := (compact_cut hk.compact v b).measure_lt_top (μ := volume)
  have ht' := lt_of_le_of_lt (measure_mono hs) ht
  have hp : 0 < volume.real S :=
    ENNReal.toReal_pos (ho.measure_pos volume (hk.strip_nonempty hab hl hr)).ne' ht'.ne
  have hu : cut K v a ∪ S ⊆ cut K v b :=
    union_subset (fun _ hx => ⟨hx.1,le_trans hx.2 hab.le⟩) hs
  have h := measureReal_mono hu ht.ne
  rw [measureReal_union hd ho.measurableSet
    (compact_cut hk.compact _ _).measure_lt_top.ne ht'.ne] at h
  exact lt_of_lt_of_le (lt_add_of_pos_right _ hp) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle
end

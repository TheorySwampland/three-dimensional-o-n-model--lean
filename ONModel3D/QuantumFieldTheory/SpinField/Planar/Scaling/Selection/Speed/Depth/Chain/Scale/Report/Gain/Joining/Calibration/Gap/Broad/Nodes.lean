module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.First

/-! The first batch normalizes the larger slot at level one.
All later placements therefore use the old normalized child frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Width

open Network Network.Flow Finset Function
open Slot (Local ValidLocal)
open Letter.Period.Magnetic.Initial.Place (act)
open Mark.Tree (nodes)
open scoped Classical

variable {κ : Type} {F : Frame κ} {m M N n c : ℕ} {u v : ℝ}
    (h : Width F u v) (Y : Fan F m M N n u)
    {s : Finset (Fin n)} (hs : Span Y.bin M N 0 c s)
    (hk : Y.k ∉ s) (hm : 1 ≤ M) (hc : 1 ≤ c)
    (x : Fin n → Local F u) (hx : ValidLocal F v (x Y.k).val)

def block := (h.first Y hs hk hm hc).assemble (x ∘ Y.index s)

include hx

theorem block_mem (w : Item) :
    w ∈ (nodes (h.block Y hs hk hm hc x).val).image (act (Y.parent c)) ↔
      ∃ i ∈ insert Y.k s, w ∈ (nodes (x i).val).image (act (Y.child 1 i)) := by
  have ht (z : Item) : z ∈ nodes (h.block Y hs hk hm hc x).val ↔
      ∃ i ∈ insert Y.k s,
        z ∈ (nodes (x i).val).image (act (Y.center c i,Y.ratio 1 c i)) := by
    rw [block,Layout.nodes_iff _ _ ((h.allowed Y hs hk hm hc x).mpr hx)]
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨Y.index s j,Y.index_mem s j,hj⟩
    rintro ⟨i,hi,hz⟩
    refine ⟨(insert Y.k s).equivFin ⟨i,hi⟩,?_⟩
    simpa only [Layout.locate,first,comp_apply,Fan.index,Equiv.symm_apply_apply] using hz
  rw [mem_image]
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨i,hi,hj⟩ := (ht z).mp hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hj
    exact ⟨i,hi,mem_image.mpr ⟨t,ht,(Y.global_act 1 c i t).symm⟩⟩
  rintro ⟨i,hi,hj⟩
  obtain ⟨t,ht',rfl⟩ := mem_image.mp hj
  exact ⟨_,(ht _).mpr ⟨i,hi,mem_image_of_mem _ ht'⟩,Y.global_act 1 c i t⟩

theorem regroup (he : Margin Y.bin N (univ.erase Y.k) 0 c s) :
    nodes (h.block Y (Y.span_future (Nat.zero_le M)) (Y.not_future 0) hm
      (Nat.succ_le_of_lt ((Nat.zero_le M).trans_lt Y.b.terminal)) x).val =
      nodes (Y.whole c (update x Y.k (h.block Y hs hk hm hc x))).val := by
  ext w
  have h₀ := h.block_mem Y (Y.span_future (Nat.zero_le M)) (Y.not_future 0) hm
    (Nat.succ_le_of_lt ((Nat.zero_le M).trans_lt Y.b.terminal)) x hx w
  rw [show act (Y.parent N) = id from funext Y.terminal_act,image_id] at h₀
  rw [h₀,Y.whole_mem _ hs.stop,update_self,h.block_mem Y hs hk hm hc x hx]
  have hlo : ∀ i ∈ Y.future c,
      (update x Y.k (h.block Y hs hk hm hc x) i) = x i ∧ Y.child c i = Y.child 1 i := by
    intro i hi
    have hne := ((Y.mem_future c i).mp hi).1
    exact ⟨update_of_ne hne _ _,by simp only [Fan.child,Fan.level,ite_eq_right hne]⟩
  have heq : insert Y.k (Y.future 0) = insert Y.k s ∪ Y.future c := by
    rw [Y.split_future hs (Nat.zero_le M) he]
    ext i
    simp only [mem_union,mem_insert]
    tauto
  rw [heq]
  simp only [mem_union,or_and_right,exists_or]
  refine or_congr Iff.rfl (exists_congr fun i => and_congr_right fun hi => ?_)
  rw [(hlo i hi).1,(hlo i hi).2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Width
end

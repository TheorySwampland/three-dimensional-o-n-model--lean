module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Align.Occurrence

/-! Number every residual occurrence by its source label, including
when several labels have the same value after rounding. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align

variable {α β : Type} {u v : List β} {w : Multiset α}

theorem partition (f : α → β) (h : (v : Multiset β) = ↑u + w.map f) :
    ∃ e : Fin u.length ⊕ Fin w.toList.length ≃ Fin v.length,
      (∀ i, v.get (e (.inl i)) = u.get i) ∧
      (∀ i, v.get (e (.inr i)) = f (w.toList.get i)) := by
  have hp : (u ++ w.toList.map f).Perm v := by
    apply Multiset.coe_eq_coe.mp
    rw [← Multiset.coe_add,← Multiset.map_coe,Multiset.coe_toList,h]
  obtain ⟨e,he⟩ := permute hp
  let hlen : u.length + w.toList.length = (u ++ w.toList.map f).length := by
    rw [List.length_append,List.length_map]
  let d := finSumFinEquiv.trans (finCongr hlen)
  refine ⟨d.trans e,?_,?_⟩
  · intro i
    rw [Equiv.trans_apply,he,List.get_eq_getElem,List.getElem_append_left
      (show (d (Sum.inl i)).val < u.length from i.isLt)]
    rfl
  intro i
  rw [Equiv.trans_apply,he,List.get_eq_getElem,List.getElem_append_right
    (show u.length ≤ (d (Sum.inr i)).val from Nat.le_add_right _ i.val),List.getElem_map]
  simp only [d,Equiv.trans_apply,finSumFinEquiv_apply_right,finCongr_apply,
    Fin.val_cast,Fin.val_natAdd,Nat.add_sub_cancel_left,List.get_eq_getElem]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Remote

/-! A well separated outer template remains a legal test for any smaller protection at the matching period. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change

open Mark Slot

theorem remote_le {κ κ' : Type} {F : Frame κ} {H : Frame κ'} {q : ℝ}
    (h : Fit H) (p : Placement H q) (hA : F.protect ≤ H.protect)
    {d : ℕ} (hd : H.period = F.period^d)
    (i : Fin H.ends.count) : Book.Remote F (H.topWord i Frame.unit.2) := by
  have hle : F.protect * H.ends.unit.val ≤ H.protect * H.ends.unit.val :=
    mul_le_mul_of_nonneg_right hA H.ends.unit.property.le
  have hclear : (H.ends.outer i).Clear F.protect H.ends.unit :=
    fun j k hjk => (mul_le_mul_of_nonneg_left hle (by norm_num : (0:ℝ) ≤ 2)).trans_lt
      (h.outer i j k hjk)
  refine ⟨hclear.legal _,tuned_top p hd i,fun j => Or.inl ?_⟩
  have hh := h.upper i Frame.unit.2 j
  rw [sub_zero] at hh
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hA
    (mul_nonneg H.ends.unit.property.le Frame.unit.2.property.le))).trans_lt hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change
end

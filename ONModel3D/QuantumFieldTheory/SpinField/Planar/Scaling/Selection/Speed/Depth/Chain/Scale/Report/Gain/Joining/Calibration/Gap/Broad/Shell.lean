module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Trace.Observe

/-! One period of extra size is reserved at the root. Only its
occupied radius contributes to the geometric separation inequalities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad

open Network Network.Flow Finset
open Letter.Period.Magnetic.Report (tile)
open scoped Classical

variable {κ : Type} {F : Frame κ} {m M N n c : ℕ} {u v : ℝ}

structure Width (F : Frame κ) (u v : ℝ) : Prop where
  pos : 0 < v
  le : v ≤ u
  edge : F.ratio.val*v + u ≤ 1

def widthAt (Y : Fan F m M N n u) (v : ℝ) (i : Fin n) := if i = Y.k then v else u

namespace Width

variable (h : Width F u v) (Y : Fan F m M N n u)
    {s : Finset (Fin n)} (hs : Span Y.bin M N 0 c s)
    (hk : Y.k ∉ s) (hm : 1 ≤ M) (hc : 1 ≤ c)

include h hs hk hm hc in
theorem contained (i : Fin n) (hi : i ∈ insert Y.k s) :
    ‖Y.x i - Y.origin c‖ + (tile F m (Y.level 1 i)).val*widthAt Y v i ≤ (tile F m c).val*u := by
  rcases mem_insert.mp hi with he|hi
  · subst i
    have ht : Span Y.bin M N 1 c ∅ := ⟨.inl hm,hs.stop,hc,by simp,by simp⟩
    rw [widthAt,Fan.level,ite_eq_left rfl,ite_eq_left rfl]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left h.le (tile F m 1).property.le)).trans
      ((Y.root_inside ht).resolve_right (ne_of_lt (hm.trans_lt Y.b.terminal)))
  have he : i ≠ Y.k := fun e => hk (e ▸ hi)
  rw [widthAt,Fan.level,ite_eq_right he,ite_eq_right he]
  exact Y.inner hs hk i hi

include h in
theorem away {i : Fin n} (hi : i ≠ Y.k) :
    (tile F m 1).val*v + (tile F m (Y.depth i)).val*u ≤ ‖Y.x i - Y.x Y.k‖ := by
  have hb := Y.separation i Y.k hi
  have ha := (Y.b.mono (Nat.zero_le _)).trans hb
  have he : (tile F m 1).val = (tile F m 0).val * F.ratio.val := by
    change F.ratio.val^1 / _ = F.ratio.val^0 / _ * _
    rw [pow_zero,pow_one,div_mul_eq_mul_div,one_mul]
  rw [he,mul_assoc]
  refine (add_le_add (mul_le_mul_of_nonneg_right ha (mul_pos F.ratio.property h.pos).le)
    (mul_le_mul_of_nonneg_right hb Y.pos.le)).trans ?_
  rw [← mul_add]
  exact mul_le_of_le_one_right (norm_nonneg _) h.edge

include h in
theorem apart (i j : Fin n) (hne : i ≠ j) :
    (tile F m (Y.level 1 i)).val*widthAt Y v i +
      (tile F m (Y.level 1 j)).val*widthAt Y v j ≤ ‖Y.x i-Y.x j‖ := by
  by_cases hi : i = Y.k
  · subst i
    simp only [widthAt,Fan.level,ite_true,ite_eq_right hne.symm]
    rw [norm_sub_rev]
    exact h.away Y hne.symm
  by_cases hj : j = Y.k
  · subst j
    simp only [widthAt,Fan.level,ite_true,ite_eq_right hi]
    rw [add_comm]
    exact h.away Y hi
  simp only [widthAt,Fan.level,ite_eq_right hi,ite_eq_right hj]
  have he := Y.separation j i hne.symm
  rw [norm_sub_rev] at he
  refine (add_le_add (mul_le_mul_of_nonneg_right (Y.separation i j hne) Y.pos.le)
    (mul_le_mul_of_nonneg_right he Y.pos.le)).trans ?_
  nlinarith only [Y.small,norm_nonneg (Y.x i-Y.x j)]

end Width
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad
end

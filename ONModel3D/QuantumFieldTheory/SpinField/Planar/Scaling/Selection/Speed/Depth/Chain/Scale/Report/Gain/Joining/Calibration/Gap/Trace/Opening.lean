module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Trace.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Place.Change

/-! On a vacant interval, both endpoints have the same outer sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Fan

open Network.Flow Finset
open Letter.Period.Magnetic Report Initial.Place
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {κ : Type} {F : Frame κ} {u : ℝ} {m M N n a c : ℕ}
    (Y : Fan F m M N n u) {s : Finset (Fin n)}

theorem same_future (ha : a ≤ M) (hc : c ≤ M) (hac : a ≤ c)
    (he : Margin Y.bin N (univ.erase Y.k) a c ∅) :
    Y.future a = Y.future c := by
  have hs : Span Y.bin M N a c ∅ :=
    ⟨.inl ha,.inl hc,hac,by simp,by simp⟩
  have ht := Y.split_future hs ha he
  ext i
  by_cases hi : i = Y.k
  · subst i
    simp only [Y.not_future]
  simpa only [mem_insert,hi,false_or,empty_union] using Finset.ext_iff.mp ht i

theorem center_final (i : Fin n) : Y.center N i = Y.x i := by
  rw [center,Y.b.full,inv_one,one_smul,origin,ite_eq_left rfl,sub_zero]

theorem ratio_final (a : ℕ) (i : Fin n) :
    (Y.ratio a N i).val = (tile F m (Y.level a i)).val := by
  change _ / (tile F m N).val = _
  rw [Y.b.full,div_one]

theorem align (ha : a ≤ M) (hc : c ≤ M) (hac : a ≤ c) (hk : Y.k ∉ s)
    (hs : Span Y.bin M N a N s) (ht : Span Y.bin M N c N s) :
    Align (Y.layout ht hk hc) (Y.layout hs hk ha) (Y.slot s) (c-a) := by
  refine ⟨rfl,?_,?_⟩
  · intro j hj
    have he : Y.index s j ≠ Y.k := fun h =>
      hj (Y.index_injective s (h.trans (Y.index_slot s).symm))
    apply Subtype.ext
    change (Y.ratio a N (Y.index s j)).val = (Y.ratio c N (Y.index s j)).val
    rw [Y.ratio_final,Y.ratio_final,level,level,ite_eq_right he,ite_eq_right he]
  apply Subtype.ext
  change (Y.ratio a N (Y.index s (Y.slot s))).val =
    (Y.ratio c N (Y.index s (Y.slot s))).val * (Slot.scale F (c-a)).val
  rw [Y.index_slot,Y.ratio_final,Y.ratio_final,level,level,ite_eq_left rfl,
    ite_eq_left rfl,Slot.scale_val]
  change F.ratio.val^a / (width m:ℝ) = F.ratio.val^c / (width m:ℝ) * _
  conv => rhs; lhs; lhs; rw [← Nat.add_sub_of_le hac,pow_add]
  rw [div_mul_eq_mul_div,mul_assoc,mul_inv_cancel₀ (pow_pos F.ratio.property _).ne',mul_one]

theorem opening (hc : c ≤ M) (hn : c ≠ 0) (hσ : Y.b.fraction + u ≤ 1)
    (hr : ‖Y.x Y.k‖ + (tile F m M).val ≤ u) :
    Open (Y.layout (Y.span_future hc) (Y.not_future _) hc) (Y.slot (Y.future c)) := by
  let s := Y.future c
  constructor
  · change ‖Y.center N (Y.index s (Y.slot s))‖ + (Y.ratio c N (Y.index s (Y.slot s))).val ≤ u
    rw [Y.index_slot,Y.center_final,Y.ratio_final,level,ite_eq_left rfl]
    exact (add_le_add le_rfl (Y.b.mono hc)).trans hr
  intro j hj
  have he : Y.index s j ≠ Y.k := fun h =>
    hj (Y.index_injective s ((Y.index_slot s).trans h.symm))
  have hi := (mem_insert.mp (Y.index_mem s j)).resolve_left he
  have hl := Y.b.below ((Y.mem_future c _).mp hi).2.2 hn
  have hs := Y.separation (Y.index s j) Y.k he
  change (Y.ratio c N (Y.index s (Y.slot s))).val + (Y.ratio c N (Y.index s j)).val * u ≤
      ‖Y.center N (Y.index s (Y.slot s)) - Y.center N (Y.index s j)‖
  rw [Y.index_slot,Y.center_final,Y.center_final,Y.ratio_final,Y.ratio_final,
    level,ite_eq_left rfl,level,ite_eq_right he,norm_sub_rev]
  refine (add_le_add hl (mul_le_mul_of_nonneg_right hs Y.pos.le)).trans ?_
  rw [mul_comm _ u,← add_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) hσ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Fan
end

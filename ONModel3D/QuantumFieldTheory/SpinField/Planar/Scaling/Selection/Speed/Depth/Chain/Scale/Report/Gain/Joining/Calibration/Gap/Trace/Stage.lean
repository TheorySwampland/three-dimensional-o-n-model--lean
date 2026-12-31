module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Trace.Many
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Place.Batch

/-! The active set at each phase consists of the moving root together
with the sites whose bins are still ahead of it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Fan

open Network Network.Flow Finset Function
open Slot (Mass Local point)
open Letter.Period.Magnetic Letter.Period.Magnetic.Initial

variable {κ : Type} {F : Frame κ} {u : ℝ} {m M N n a c : ℕ}
    (Y : Fan F m M N n u) {s : Finset (Fin n)}
local notation "E" => Mass F u

def future (a : ℕ) : Finset (Fin n) := univ.filter fun i => i ≠ Y.k ∧ a ≠ N ∧ a ≤ Y.bin i

theorem mem_future (a : ℕ) (i : Fin n) : i ∈ Y.future a ↔
    i ≠ Y.k ∧ a ≠ N ∧ a ≤ Y.bin i := by simp [future]

theorem not_future (a : ℕ) : Y.k ∉ Y.future a := by simp [Y.mem_future]

theorem span_future (ha : a ≤ M) : Span Y.bin M N a N (Y.future a) :=
  ⟨.inl ha,.inr rfl,ha.trans Y.b.terminal.le,
    fun i hi => ((Y.mem_future a i).mp hi).2.2,fun _ _ => .inr rfl⟩

theorem future_terminal : Y.future N = ∅ := by simp [future]

variable (hs : Span Y.bin M N a c s) (hk : Y.k ∉ s) (ha : a ≤ M)

include hs hk in
theorem future_disjoint : Disjoint s (insert Y.k (Y.future c)) := by
  refine disjoint_left.mpr fun i hi he => ?_
  rcases mem_insert.mp he with rfl|h
  · exact hk hi
  obtain ⟨_,hne,hl⟩ := (Y.mem_future _ i).mp h
  have := (hs.upper i hi).resolve_right hne
  omega

include hs ha in
theorem split_future (he : Margin Y.bin N (univ.erase Y.k) a c s) :
    insert Y.k (Y.future a) = s ∪ insert Y.k (Y.future c) := by
  have ht := Y.b.terminal
  have hv := hs.mono
  ext i
  simp only [mem_insert,mem_union,Y.mem_future]
  by_cases h : i = Y.k
  · exact iff_of_true (.inl h) (.inr (.inl h))
  have hu := he.apart i (mem_erase.mpr ⟨h,mem_univ _⟩)
  constructor
  · rintro (e|⟨_,_,hl⟩)
    · exact (h e).elim
    by_cases hi : i ∈ s
    · exact .inl hi
    have hb := Y.b.cap ‖Y.x i-Y.x Y.k‖
    change Y.bin i ≤ M at hb
    have hle : c ≤ Y.bin i := (hu.resolve_left (by omega)).resolve_left
      (by omega) |>.resolve_left hi
    exact .inr (.inr ⟨h,by omega,hle⟩)
  rintro (e|e|⟨_,_,hl⟩)
  · exact .inr ⟨h,by omega,hs.lower i e⟩
  · exact .inl e
  exact .inr ⟨h,by omega,hv.trans hl⟩

variable (η : Wide) (hA : 1 ≤ F.protect)

def group (V : Fin n → E) :=
  (Y.layout hs hk ha).product η hA Y.small (V ∘ Y.index s)

theorem group_many (L : Table.Map (Local F u)) :
    Many (insert Y.k s) (fun V => Letter.Period.Magnetic.N.eval _ (Y.group hs hk ha η hA V) L) := by
  constructor
  · intro V i hi
    let j := (insert Y.k s).equivFin ⟨i,hi⟩
    have he : Y.index s j = i := congrArg Subtype.val ((insert Y.k s).equivFin.symm_apply_apply _)
    have hu (x : E) : update V i x ∘ Y.index s = update (V ∘ Y.index s) j x := by
      funext l
      by_cases hl : l = j
      · subst l
        rw [comp_apply,he,update_self,update_self]
      have hm := (Y.index_injective s).ne hl
      rw [he] at hm
      rw [comp_apply,update_of_ne hm,update_of_ne hl,comp_apply]
    simpa only [group,hu] using
      product_tested (Y.layout hs hk ha) η hA Y.small (V ∘ Y.index s) j L
  intro V i hi x
  have he : update V i x ∘ Y.index s = V ∘ Y.index s := by
    funext j
    have hn : Y.index s j ≠ i := fun e => hi (e ▸ Y.index_mem s j)
    rw [comp_apply,update_of_ne hn,comp_apply]
  rw [group,he,group]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Fan
end

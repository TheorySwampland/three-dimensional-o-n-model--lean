module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Trace.Nodes

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Fan

open Network Network.Flow Finset Function
open Slot (Mass Local point)
open Letter.Period.Magnetic Letter.Period.Magnetic.Initial
open Report (tile)
open Initial.Place (act stack_mem)
open Mark.Tree (nodes)
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u : ℝ} {m M N n a c : ℕ}
    (Y : Fan F m M N n u) {s : Finset (Fin n)}
    (hs : Span Y.bin M N a c s) (hk : Y.k ∉ s) (ha : a ≤ M)

local notation "W" => Local F u

def whole (a : ℕ) (x : Fin n → W) : W :=
  if h : a ≤ M then Y.block (Y.span_future h) (Y.not_future a) h x else x Y.k

theorem terminal_act (w : Item) : act (Y.parent N) w = w := by
  have hx (x : Point 2) : (tile F m N).val • x + Y.origin N = x := by
    rw [Y.b.full,one_smul,origin,ite_eq_left rfl,add_zero]
  have ht (t : Spacing) : tile F m N * t = t := by
    apply Subtype.ext
    change (tile F m N).val * t.val = _
    rw [Y.b.full,one_mul]
  rcases w with ⟨x,t,j⟩ | ⟨x,t,n⟩
  · exact congrArg Sum.inl (Prod.ext (hx x) (Prod.ext (ht t) rfl))
  exact congrArg Sum.inr (Prod.ext (hx x) (Prod.ext (ht t) rfl))

theorem root_act (a : ℕ) (h : a ≤ M) : Y.child a Y.k = Y.parent a := by
  simp only [child,parent,level,origin,ite_true,
    ite_eq_right (h.trans_lt Y.b.terminal).ne]

theorem whole_mem (a : ℕ) (h : a ≤ M ∨ a = N) (x : Fin n → W) (w : Item) :
    w ∈ nodes (Y.whole a x).val ↔
      w ∈ (nodes (x Y.k).val).image (act (Y.parent a)) ∨
      ∃ i ∈ Y.future a, w ∈ (nodes (x i).val).image (act (Y.child a i)) := by
  have ht : ∀ w, act (Y.parent N) w = id w := Y.terminal_act
  rcases h with h|rfl
  · rw [whole,dite_eq_left h]
    have hb := Y.block_mem (Y.span_future h) (Y.not_future a) h x w
    rw [funext ht,image_id] at hb
    simp only [hb,mem_insert,or_and_right,exists_or,exists_eq_left,Y.root_act a h]
  rw [whole,dite_eq_right Y.b.terminal.not_ge,Y.future_terminal,funext ht,image_id]
  simp

include hs hk ha in
theorem regroup (he : Margin Y.bin N (univ.erase Y.k) a c s)
    (x : Fin n → W) :
    nodes (Y.whole a x).val =
      nodes (Y.whole c (update x Y.k (Y.block hs hk ha x))).val := by
  ext w
  rw [Y.whole_mem _ hs.start,Y.whole_mem _ hs.stop,update_self,Y.block_mem hs hk ha]
  have hlo : ∀ i ∈ Y.future c,
      (update x Y.k (Y.block hs hk ha x) i) = x i ∧ Y.child c i = Y.child a i := by
    intro i hi
    have hne := ((Y.mem_future c i).mp hi).1
    exact ⟨update_of_ne hne _ _,by simp only [child,level,ite_eq_right hne]⟩
  have hsplit : Y.future a = s ∪ Y.future c := by
    ext i
    by_cases h : i = Y.k
    · subst i
      simp only [Y.not_future,mem_union,hk,or_self]
    have ht := Y.split_future hs ha he
    simpa only [mem_insert,h,false_or,mem_union] using Finset.ext_iff.mp ht i
  simp only [mem_insert,Y.root_act a ha,hsplit,mem_union,or_and_right,exists_or,exists_eq_left,or_assoc]
  refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
  exact
    exists_congr fun i => and_congr_right fun hi => by rw [(hlo i hi).1,(hlo i hi).2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Fan
end

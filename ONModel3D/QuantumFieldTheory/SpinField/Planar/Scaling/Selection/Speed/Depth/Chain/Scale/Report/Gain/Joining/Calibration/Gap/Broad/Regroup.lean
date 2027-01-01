module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Group

/-! Read the initial array as one wide attachment followed by a
standard exterior product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Width

open Network Network.Flow Finset Function
open Slot (Local Mass point ValidLocal)
open Letter.Period.Magnetic.Initial (Tested)
open scoped Classical

variable {κ : Type} {F : Frame κ} {m M N n c : ℕ} {u v : ℝ}
    (h : Width F u v) (Y : Fan F m M N n u)
    {s : Finset (Fin n)} (hs : Span Y.bin M N 0 c s)
    (hk : Y.k ∉ s) (hm : 1 ≤ M) (hc : 1 ≤ c)
    (η : Wide) (hA : 1 ≤ F.protect) {L : Mass F u →L[ℝ] ℝ}

def whole (hm : 1 ≤ M) :=
  h.group Y (Y.span_future (Nat.zero_le M)) (Y.not_future 0) hm
    (Nat.succ_le_of_lt ((Nat.zero_le M).trans_lt Y.b.terminal)) η hA

def start (hm : 1 ≤ M) (L : Mass F u →L[ℝ] ℝ) (V : Fin n → Mass F u) :=
  L.comp (h.attach Y (Y.span_future (Nat.zero_le M)) (Y.not_future 0) hm
    (Nat.succ_le_of_lt ((Nat.zero_le M).trans_lt Y.b.terminal)) η hA V)

include hs hk hm hc in
theorem regroup_read (he : Margin Y.bin N (univ.erase Y.k) 0 c s)
    (hL : Tested L) (hp : Fan.Permutes η L) (V : Fin n → Mass F u) (z : Mass F u) :
    h.start Y η hA hm L V z =
      Y.observe η hA L V c (h.attach Y hs hk hm hc η hA V z) := by
  have hf : Many (insert Y.k (Y.future 0)) (fun W => L (h.whole Y η hA hm W)) := by
    obtain ⟨P,hP⟩ := hL
    simp only [whole,hP]
    exact h.many Y _ _ _ _ η hA P
  rw [Y.split_future hs (Nat.zero_le M) he] at hf
  have hg := (Y.read_many η hA L hL _ hs.stop).substitute (mem_insert_self _ _)
    (Y.future_disjoint hs hk) _ (h.many Y hs hk hm hc η hA)
  have ht := hf.agree η hg
  have hd (x : Fin n → Local F u) :
      L (h.whole Y η hA hm (fun i => point η (x i))) = Y.read η hA L c
        (update (fun i => point η (x i)) Y.k (h.group Y hs hk hm hc η hA (fun i => point η (x i)))) := by
    rw [whole,h.group_point,h.group_point]
    by_cases hx : ValidLocal F v (x Y.k).val
    · rw [ite_eq_left hx,ite_eq_left hx]
      have hu : update (fun i => point η (x i)) Y.k (point η (h.block Y hs hk hm hc x)) =
          fun i => point η (update x Y.k (h.block Y hs hk hm hc x) i) := by
        funext i
        by_cases hi : i = Y.k <;> simp [hi]
      rw [hu,Y.read_point]
      exact hp _ _ (h.regroup Y hs hk hm hc x hx he)
    rw [ite_eq_right hx,ite_eq_right hx,Y.read_update,map_zero,map_zero]
  have hv := congrFun (ht hd) (update V Y.k z)
  rw [update_idem,Y.read_update] at hv
  rw [start,ContinuousLinearMap.comp_apply,h.attach_apply,h.attach_apply]
  exact hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Width
end

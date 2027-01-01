module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Service
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Trace.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Align

/-! A remote reading of the moving root is unchanged by a replacement
valid in every socket. The remaining sites can be arbitrary measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad

open Network Network.Flow Finset
open Slot (Mass Room Local point pairing readAt)
open Letter.Period.Magnetic Letter.Period.Magnetic.Initial
open Report (tile)
open Initial.Window (shrink shrink_point shrink_tested)
open Mark.Tree (nodes_join nodes_scale)
open Mark.Book (Remote)
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ : ℝ} {η : Wide} {m M N n a c : ℕ}
    (Y : Fan F m M N n u) (h : Room F u η γ) (o : F.Tables)
    (O : Family)
local notation "E" => Mass F u
open Fan

open Symmetry.Cube (Cover probe aligned one_slot separate socket_remote)
open Letter.Period.Magnetic.Recovery

variable {O} (hO : Symmetry.Cube.Cover F u O)
    (hi : Place.Invariant F (Flow.value F.cost F.period_pos o η.width))
include hO hi

theorem substitute {T : E →L[ℝ] E} (ha : a ≤ M) (hc : c ≤ M) (hac : a < c)
    (he : Margin Y.bin N (univ.erase Y.k) a c ∅)
    (hσ : Y.b.fraction + u ≤ 1) (hr : ‖Y.x Y.k‖ + (tile F m M).val < u)
    (ht : Replaces h o (c-a) T) (V : Fin n → E) (z : E) :
    Y.observe η h.fit.one (Symmetry.Cube.probe h o O) V a z =
      Y.observe η h.fit.one (Symmetry.Cube.probe h o O) V c (T z) := by
  have hs := Y.same_future ha hc hac.le he
  let s := Y.future c
  have hk := Y.not_future c
  have hf : Span Y.bin M N a N (Y.future c) := by rw [← hs]; exact Y.span_future ha
  have hu := Y.opening hc (Nat.ne_zero_of_lt hac) hσ hr.le
  let S := Y.layout (Y.span_future hc) hk hc
  let R := Y.layout hf hk ha
  have hb := Y.align ha hc hac.le hk hf (Y.span_future hc)
  have hw : Y.attach (Y.span_future ha) (Y.not_future a) ha η h.fit.one V =
      Y.attach hf hk ha η h.fit.one V := by
    exact Y.attach_eq h _ _ _ _ _ V hs
  have hu' : Full.Open S (Y.slot s) := by
    refine ⟨?_,hu.apart⟩
    change ‖Y.center N (Y.index s (Y.slot s))‖ + (Y.ratio c N (Y.index s (Y.slot s))).val < u
    rw [Y.index_slot,Y.center_final,Y.ratio_final,level,ite_eq_left rfl]
    exact lt_of_le_of_lt (add_le_add le_rfl (Y.b.mono hc)) hr
  have hb' : Full.Aligned S R (Y.slot s) (c-a) := ⟨hb.center,hb.other,hb.scale_eq⟩
  rw [observe,observe,dite_eq_left ha,dite_eq_left hc,hw]
  refine Place.mixed η (Y.slot s) z (T z) (separate h o R O)
    (separate h o S O) (fun x => ?_) (V ∘ Y.index s)
  rw [aligned h o hb' x O,one_slot h o hO hi S _ x,one_slot h o hO hi S _ x]
  exact ht _ (socket_remote S x _ h.fit.one hO hu') z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad
end

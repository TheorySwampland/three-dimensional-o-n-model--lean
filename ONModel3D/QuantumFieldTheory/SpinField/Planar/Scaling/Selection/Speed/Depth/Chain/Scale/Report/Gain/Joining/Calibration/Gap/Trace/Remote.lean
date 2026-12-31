module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Trace.Observe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Trace.Opening

/-! A remote reading of the moving root is unchanged by a replacement
valid in every socket. The remaining sites can be arbitrary measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Fan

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
    (d : ℕ) (O : Family)
local notation "E" => Mass F u
local notation "x₀" => F.slice o η.width

def outer : E →L[ℝ] ℝ := (pairing h.fit.one h.upper η O o x₀).comp (shrink h d)

theorem outer_tested : Tested (outer h o d O) :=
  shrink_tested h d (readAt h.fit.one h.upper η O o x₀)

theorem trivial_act (i : Item) : Place.act (0,⟨1,one_pos⟩) i = i := by
  rw [Place.act,Network.Flow.scale_one]
  cases i <;> simp [Placement.shift]

theorem attach_eq {r s : Finset (Fin n)}
    (hr : Span Y.bin M N a c r) (hs : Span Y.bin M N a c s)
    (hk : Y.k ∉ r) (hk' : Y.k ∉ s) (ha : a ≤ M) (V : Fin n → E) (he : r = s) :
    Y.attach hr hk ha η h.fit.one V = Y.attach hs hk' ha η h.fit.one V := by
  subst s
  rfl

variable {O} (hO : Remote F O)
    (hi : Place.Invariant F (value F.cost F.period_pos o η.width))
include hO hi

theorem outer_permutes : Permutes η (outer h o d O) := by
  intro x y he
  simp only [outer,ContinuousLinearMap.comp_apply,shrink_point,Slot.pairing_point,F.put_slice]
  refine hi (0,⟨1,one_pos⟩) _ _ (Place.global_valid h hO d x) (Place.global_valid h hO d y) ?_
  change (Mark.Tree.nodes (join O (Slot.shrinkBy (Slot.scale F d) x.val))).image _ =
    Mark.Tree.nodes (join O (Slot.shrinkBy (Slot.scale F d) y.val))
  have ht : Place.act (0,⟨1,one_pos⟩) = id := funext trivial_act
  rw [ht,image_id,nodes_join,nodes_join,nodes_scale,nodes_scale,he]

def Replaces (h : Room F u η γ) (o : F.Tables) (b : ℕ) (T : E →L[ℝ] E) :=
  ∀ W : Family, Remote F W → ∀ z, pairing h.fit.one h.upper η W o (F.slice o η.width) (shrink h b z) =
    pairing h.fit.one h.upper η W o (F.slice o η.width) (T z)

theorem substitute {T : E →L[ℝ] E} (ha : a ≤ M) (hc : c ≤ M) (hac : a < c)
    (he : Margin Y.bin N (univ.erase Y.k) a c ∅)
    (hσ : Y.b.fraction + u ≤ 1) (hr : ‖Y.x Y.k‖ + (tile F m M).val ≤ u)
    (ht : Replaces h o (c-a) T) (V : Fin n → E) (z : E) :
    Y.observe η h.fit.one (outer h o d O) V a z =
      Y.observe η h.fit.one (outer h o d O) V c (T z) := by
  have hs := Y.same_future ha hc hac.le he
  let s := Y.future c
  have hk := Y.not_future c
  have hf : Span Y.bin M N a N (Y.future c) := by rw [← hs]; exact Y.span_future ha
  have hu := Y.opening hc (Nat.ne_zero_of_lt hac) hσ hr
  let S := Y.layout (Y.span_future hc) hk hc
  let R := Y.layout hf hk ha
  have hb := Y.align ha hc hac.le hk hf (Y.span_future hc)
  have hw : Y.attach (Y.span_future ha) (Y.not_future a) ha η h.fit.one V =
      Y.attach hf hk ha η h.fit.one V := by
    exact Y.attach_eq h _ _ _ _ _ V hs
  rw [observe,observe,dite_eq_left ha,dite_eq_left hc,hw]
  refine Place.mixed η (Y.slot s) z (T z) (Place.separate h o d O R)
    (Place.separate h o d O S) (fun x => ?_) (V ∘ Y.index s)
  rw [Place.smaller h o d hO hi hu x hb,Place.larger h o d hO hi hu x]
  exact ht _ (Place.socket_remote hu h x d hO) z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Fan
end

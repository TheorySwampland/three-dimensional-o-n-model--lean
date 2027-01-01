module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Column.Socket
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Local.Shift

/-! Identify the two kinds of slots of the paired reading. Unmerged
sites retain their literal coordinates, while each chosen template
point lies at the corresponding integer translation from the root. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Column

open Network Network.Flow Finset Function
open Slot (Room scale)
open Letter.Period.Magnetic
open Report (tile zone center)
open Packing (Grid)
open Initial.Place (act)
open Physical (located Located)
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Acceleration.Menu (Fits picked)
open scoped Classical

theorem comp {p q r : Sphere} (hx : p.2.val • q.1 + p.1 = r.1)
    (hs : p.2.val * q.2.val = r.2.val) : act p ∘ act q = act r := by
  have he (z : Point 2) : p.2.val • (q.2.val • z + q.1) + p.1 = r.2.val • z + r.1 := by
    rw [smul_add,smul_smul,hs,add_assoc,hx]
  have ht (t : Spacing) : p.2 * (q.2 * t) = r.2 * t := by
    apply Subtype.ext
    change p.2.val*(q.2.val*t.val) = r.2.val*t.val
    rw [← mul_assoc,hs]
  funext i
  rcases i with ⟨x,t,j⟩ | ⟨x,t,n⟩
  · exact congrArg Sum.inl (Prod.ext (he x) (Prod.ext (ht t) rfl))
  exact congrArg Sum.inr (Prod.ext (he x) (Prod.ext (ht t) rfl))

variable {κ : Type} {F : Frame κ} {u t γ : ℝ} {η : Wide}
    {m M N l a q w n j : ℕ} {p : Flow.Pattern} (h : Room F u η γ)
    (Y : Fan F m M N l u) (ha : a ≤ M)

local notation "e" => Array.split (Y.not_future a)
local notation "r" => Subtype.val (scale F w)
local notation "I" => { i // i ∈ zone m t }

theorem index (i : ↥(Y.future a) ⊕ Unit) :
    Y.index (Y.future a) ((Array.split (Y.not_future a)).symm i) = i.elim Subtype.val (fun _ => Y.k) := by
  change ((insert Y.k (Y.future a)).equivFin.symm _).val = _
  rw [← Array.label_split (Y.not_future a),Equiv.apply_symm_apply]
  cases i <;> rfl

theorem position (x : Grid m)
    (ht : Local.Tile F.ratio.val q a w) (hn : n ≤ a)
    (hx : Y.x Y.k = Report.center x) (b : Fits F u r q j n p)
    (f : ↥(Y.future a) → I) (g : Fin p.size → I)
    (hf : ∀ i, Y.x i.val = Report.center (f i).val)
    (hg : ∀ i, (g i).val.val = x.val + (picked r (scale F j).val q (p.point i)).val) :
    Located (Y.raw ha) (spread h b (a-n)) e f g := by
  constructor
  · intro i
    have he : Y.index (Y.future a) ((Array.split (Y.not_future a)).symm (.inl i)) = i.val := index Y _
    have hi := ((Y.mem_future a _).mp i.property).1
    have hc : (Y.raw ha).center ((Array.split (Y.not_future a)).symm (.inl i)) = Report.center (f i).val :=
      (Y.stage_center ha _).trans (by rw [he,hf i])
    have hs : (Y.raw ha).scale ((Array.split (Y.not_future a)).symm (.inl i)) = tile F m 0 := by
      apply Subtype.ext
      rw [Y.raw_scale,he,ite_eq_right hi]
    rw [located,hc,hs]
  intro i
  have he : Y.index (Y.future a) ((Array.split (Y.not_future a)).symm (.inr ())) = Y.k := index Y _
  have hc : (Y.raw ha).center ((Array.split (Y.not_future a)).symm (.inr ())) = Report.center x :=
    (Y.stage_center ha _).trans (by rw [he,hx])
  have hs : (Y.raw ha).scale ((Array.split (Y.not_future a)).symm (.inr ())) = tile F m a := by
    apply Subtype.ext
    rw [Y.raw_scale,he,ite_eq_left rfl]
  rw [located,located,hc,hs,spread_scale,Nat.add_sub_of_le hn]
  apply comp
  · change (tile F m a).val • (r • Recovery.Layer.Match.Stair.point q
      (picked r (scale F j).val q (p.point i)).val) + Report.center x = Report.center (g i).val
    unfold Report.center
    rw [hg,Slot.scale_val F w]
    exact ht.position m x.val _
  change (tile F m a).val * (scale F a).val = (tile F m 0).val
  rw [Report.tile_zero,Slot.scale_val]
  change F.ratio.val^a / _ * _ = _
  rw [div_eq_inv_mul,mul_assoc,mul_inv_cancel₀ (pow_pos F.ratio.property _).ne',mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Column
end

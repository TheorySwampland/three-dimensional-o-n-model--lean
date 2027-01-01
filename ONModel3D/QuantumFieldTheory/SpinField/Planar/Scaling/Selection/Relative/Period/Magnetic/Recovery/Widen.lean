module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Reprice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Test

/-! Changing the allowed support commutes with the product and with exterior evaluation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery

open Network Network.Flow
open Placement (Layout)
open Slot (Mass point)
open Initial (Tested)
open UniqueCFT.Rigidity.Arc (RealJet QuotientRing)
open MvPowerSeries

variable {κ ι : Type} {F : Network.Flow.Frame κ} {q u v : ℝ} {k n M : ℕ}
    (h : q ≤ u) (η : Wide) (hA : 1 ≤ F.protect)

def widen (h : q ≤ u) (η : Wide) : Mass F q →L[ℝ] Mass F u :=
  reprice h (le_refl η.val)

theorem widen_point (w : Slot.Local F q) :
    widen h η (point η w) = point η (includeLocal h w) :=
  reprice_point h _ _

theorem widen_product (L : Layout F v q k) (T : Layout F v u k)
    (he : L.center = T.center) (hs : L.scale = T.scale) (hv : v < 1/2)
    (X : Fin k → Mass F v) :
    widen h η (L.product η hA hv X) = T.product η hA hv X := by
  refine N.ext fun t => ?_
  let z := N.tensor (Slot.Local F v) k X
  change N.eval _ (reprice h (le_refl η.val) (L.move η hA hv z)) t =
    N.eval _ (T.move η hA hv z) t
  rw [reprice,N.eval_push,Layout.move,Layout.move,N.eval_push,N.eval_push]
  refine congrArg (N.eval _ z) (Table.ext fun x => ?_)
  rw [N.pull_apply,N.pull_apply,N.pull_apply]
  have ha : includeLocal h (L.assemble x) = T.assemble x := by
    apply Subtype.ext
    refine congrArg Placement.stack (funext fun i => ?_)
    rw [Layout.families,Layout.families,he,hs]
  have hb : (L.assemble x).val = (T.assemble x).val :=
    congrArg Subtype.val ha
  rw [ha,ratio,div_self (Slot.price_pos _ _ _).ne',one_mul,Layout.ratio,Layout.ratio,hb]

variable (hq : q < 1/2) (hu : u < 1/2) (o : F.Tables) (O : Family)

theorem widen_read (x : Table.Map F.Tone) (X : Mass F q) :
    Slot.pairing hA hu η O o x (widen h η X) = Slot.pairing hA hq η O o x X := by
  have hs : Tested (fun z => Slot.pairing hA hu η O o x (widen h η z)) :=
    reprice_tested h (le_refl η.val) (Slot.readAt hA hu η O o x)
  have ht : Tested (Slot.pairing hA hq η O o x) := ⟨_,fun _ => rfl⟩
  refine congrFun (hs.ext_point η ht fun w => ?_) X
  rw [widen_point,Slot.pairing_point,Slot.pairing_point]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery
end

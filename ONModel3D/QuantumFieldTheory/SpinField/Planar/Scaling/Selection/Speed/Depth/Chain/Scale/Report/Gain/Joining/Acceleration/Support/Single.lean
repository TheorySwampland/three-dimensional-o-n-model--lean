module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Unary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Lag.Transport

/-! Recentring an isolated input after the general graph
product gives exactly the position and price used by the
one-cell linear map. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support

open Filter
open scoped Topology


open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Network.Flow.Slot (price price_pos Mass Local ValidLocal)
open Letter.Period.Magnetic (N)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r s : ℝ} {X Y : Finset Site} {n : ℕ}

open Letter.Period.Magnetic.Placement (stack empty)
open Function

open Letter.Period.Magnetic.Placement (translate_price)
open Critical (Spacing)
open Lag (Cut)
variable {a : ℕ} {x : Site} {η : Wide} {γ : ℝ}

theorem translate_place (b c : Point 2) (t : Spacing) (w : Flow.Family) :
    Letter.Period.Magnetic.Placement.translate b
      (Letter.Period.Magnetic.Placement.place c t w) =
    Letter.Period.Magnetic.Placement.place (c+b) t w := by
  let z := Slot.shrinkBy t w
  have he : Letter.Period.Magnetic.Placement.shift b ∘ Letter.Period.Magnetic.Placement.shift c =
      Letter.Period.Magnetic.Placement.shift (c+b) := by
    funext i
    cases i <;> simp [Letter.Period.Magnetic.Placement.shift,add_assoc]
  rw [Letter.Period.Magnetic.Placement.place,Letter.Period.Magnetic.Placement.place,
    Letter.Period.Magnetic.Placement.translate,Letter.Period.Magnetic.Placement.translate,
    Letter.Period.Magnetic.Placement.translate]
  change (⟨z.1,Letter.Period.Magnetic.Placement.shift b ∘
    (Letter.Period.Magnetic.Placement.shift c ∘ z.2)⟩ : Flow.Family) = _
  rw [← Function.comp_assoc,he]

namespace Layout

variable (L : Layout F u v r r (fun _ : Fin 1 => {0}) {x}) (hv : v ≤ u)
    (h : Slot.Room F u η γ) (c : Cut F u a)
    (hz : L.center 0 - r • embed x = c.z) (ht : L.scale 0 = Slot.scale F a)

def atHome (y : Local F u) :=
  Bundle.recenter x (F := F) (u := u) (r := r)
    ⟨(L.assemble (tupleOne (single r y))).val,
      (L.assemble (tupleOne (single r y))).property.enlarge hv (Finset.Subset.refl _)⟩

include hz ht in
theorem label_home (y : Local F u) : L.atHome hv y = c.label y := by
  apply Subtype.ext
  change Letter.Period.Magnetic.Placement.translate (-(r • embed x))
    (stack (L.family (tupleOne (single r y)))) = _
  rw [stack_one,family,translate_place,← sub_eq_add_neg,hz,ht]
  rfl

include hv hz ht in
theorem ratio_home (y : Local F u) :
    L.ratio (tupleOne (single r y)) η.val = c.ratio η y := by
  rw [Lag.Cut.ratio,← L.label_home hv c hz ht,ratio,Fintype.prod_unique]
  change Slot.price F η.val _ / Slot.price F η.val y.val =
    Slot.price F η.val (Letter.Period.Magnetic.Placement.translate (-(r • embed x))
      (L.assemble (tupleOne (single r y))).val) / _
  rw [translate_price]

include hz ht in
theorem home_product (y : Mass F u) :
    Bundle.home x (Bundle.extend F r hv {x} (L.product η h.fit.one h.upper
      (fun _ => toSingle r y))) = c.push h y := by
  apply N.ext
  intro f
  rw [Bundle.home,Bundle.extend,Start.includeCell,N.eval_reindex,N.eval_reindex]
  change N.eval _ (L.move η h.fit.one h.upper
    (tensor (fun _ : Fin 1 => unit F u r {0}) (fun _ => toSingle r y))) _ = _
  rw [tensor_one,move,N.eval_push,N.eval_reindex,toSingle,N.eval_reindex,Lag.Cut.push,N.eval_push]
  refine congrArg (N.eval _ y) (Network.Table.ext fun z => ?_)
  rw [N.pre_apply,N.pre_apply,N.pull_apply,N.pre_apply,N.pre_apply,N.pull_apply]
  change L.ratio (tupleOne (single r z)) η.val * f (L.atHome hv z) = _
  rw [L.label_home hv c hz ht,L.ratio_home hv c hz ht]

end Layout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support
end

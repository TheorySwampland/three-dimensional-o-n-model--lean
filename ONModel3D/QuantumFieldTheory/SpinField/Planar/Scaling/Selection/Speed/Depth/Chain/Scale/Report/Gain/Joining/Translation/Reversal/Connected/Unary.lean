module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Connected.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Unary

/-! In degree one the multilinear layout is exactly the elementary translated column, including its full site and graph price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed

open Finset Network Network.Flow Acceleration Acceleration.Start
open Letter.Period.Magnetic (N)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Calibration.Symmetry.Cube (item)
open Support (Fiber)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u r B : ℝ} {η θ : Wide}
    {X : Finset Site} {g : Group3}
    {D E : Insertion F u r X η θ B} {n k l : ℕ}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (S : Source F u r θ V)
    {w : V} {x : ℕ → N (Token F u r X)} {t : ℝ}
set_option maxHeartbeats 500000
open Stress.Fixed.Construction.Mesh.Root (embed)
open Scaling.Selection.Letter.Period.Magnetic.Placement (translate translate_price)
open Support (Layout tensor tupleOne unit tensor_one stack_one)

theorem source_one (x : Site) (e : Fin 1 ≃ ↥({x} : Finset Site)) (w : V) :
    S.product e (fun _ => w) = S.place x w := by
  let L := layout F S.pos S.lower e
  have hx (i : Fin 1) : (e i).val = x := mem_singleton.mp (e i).property
  have he (y : Fiber F (r/2) r {0}) :
      (L.assemble (tupleOne y)).val = translate (r • embed x) y.val := by
    change Letter.Period.Magnetic.Placement.stack (L.family (tupleOne y)) = _
    rw [stack_one,Layout.family,Letter.Period.Magnetic.Placement.place]
    change translate (r • embed (e 0).val)
      (Slot.shrinkBy ⟨1,one_pos⟩ y.val) = _
    rw [hx,Slot.shrinkBy,show Item.scale (⟨1,one_pos⟩ : Critical.Spacing) = id from
      funext (Flow.scale_one one_pos),Function.id_comp]
  have hr (y : Fiber F (r/2) r {0}) :
      L.ratio (tupleOne y) θ.val = 1 := by
    rw [Layout.ratio,he,translate_price,Fintype.prod_unique]
    exact div_self (Slot.price_pos ..).ne'
  have hh : (fun i => S.column (e i).val w) = fun _ : Fin 1 => S.column x w :=
    funext fun i => by rw [hx]
  change L.move θ S.protect S.small
    (tensor (fun _ : Fin 1 => unit F (r/2) r {0}) (fun i => S.column (e i).val w)) =
    includeCell F r S.lower Subset.rfl (Start.move F (r/2) r x (S.column x w))
  rw [hh,tensor_one]
  apply N.ext
  intro f
  rw [Layout.move,N.eval_push,N.eval_reindex,includeCell,N.eval_reindex,Start.move,N.eval_reindex]
  refine congrArg _ (Table.ext fun y => ?_)
  rw [N.pre_apply,N.pull_apply,N.pre_apply,N.pre_apply,hr,one_mul]
  exact congrArg f (Subtype.ext (he y))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed
end

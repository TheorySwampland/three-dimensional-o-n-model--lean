module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Aligned

/-! The identity persists for arbitrary normal inputs.
All weight factors agree before integrating the tuple. -/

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
open Letter.Period.Magnetic.Placement (translate translate_price center_shift last_shift
  first_shift hole_shift measurable_translate stack empty)
open Critical (Spacing)
variable {z : Site}

variable {P P' : Fin n → Finset Site} {Y' : Finset Site}
namespace Layout

variable (L : Layout F u v r s P Y) (R : Layout F u v r s P' Y')
    (k : Fin n → Site)

variable (h : Aligned L R k z) (η : Wide) (hA : 1 ≤ F.protect) (hu : u < 1/2)

theorem product_slide (x : ∀ i, Space F u r (P i)) :
    R.product η hA hu (fun i => displace (h.source i) (x i)) =
      displace h.target (L.product η hA hu x) := by
  let f := fun i => slide (F := F) (u := u) (r := r) (h.source i)
  let a := fun i => unit F u r (P i)
  have hf : ∀ i, Measurable (f i) := fun i => measurable_slide _
  have ha : (fun i => unit F u r (P' i)) = send f a :=
    funext fun i => (slide_unit (h.source i)).symm
  change R.move η hA hu (tensor (fun i => unit F u r (P' i))
    (fun i => N.reindex (f i) (hf i) (x i))) =
      displace h.target (L.move η hA hu (tensor a x))
  rw [ha,tensor_send a f hf]
  apply N.ext
  intro u₀
  rw [move,move,displace,N.eval_push,N.eval_reindex,N.eval_reindex,N.eval_push]
  refine congrArg (N.eval _ (tensor a x)) (Table.ext fun w => ?_)
  rw [N.pre_apply,N.pull_apply,N.pull_apply,N.pre_apply]
  exact congrArg₂ (· * ·) (ratio_slide L R k h w η.val)
    (congrArg u₀ (assemble_slide L R k h w))

end Layout


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support
end

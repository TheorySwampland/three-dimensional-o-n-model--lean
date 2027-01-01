module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.View

/-! A family of mixed exterior probes stays outside after the
physical parent is reduced by a whole number of periods. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent

open Network Network.Flow
open Slot (Mass Local Room scale)
open Letter.Period.Magnetic
open Initial.Place (Invariant Valid act restore)
open Symmetry.Cube (delayed probe)
open Mark.Tree (nodes_join nodes_scale)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ : ℝ} {η : Wide}
    (h : Room F u η γ) (o : F.Tables) (d : ℕ)
    {O : Family} (hO : Symmetry.Cube.Cover F u O)

include h hO in
theorem outside : Symmetry.Cube.Cover F u (delayed F d O) := by
  let q : Sphere := (0,scale F d)
  have he : (Mark.undo q).2.val = F.period^(-(-((F.long*d:ℕ):ℤ))) := by
    rw [zpow_neg,← Slot.scale_lattice]
    rfl
  refine ⟨⟨Placement.legal_place _ _ hO.valid.1,Placement.tuned_place _ _ he hO.valid.2⟩,fun i => ?_⟩
  have hu : 0 ≤ u := (by norm_num : (0:ℝ) ≤ 1/3).trans h.lower
  exact (hO.away i).move (q := q) (by
    change ‖(0:QFTInfra.Foundation.Point 2)‖ + (scale F d).val*u ≤ _
    rw [norm_zero,zero_add]
    exact mul_le_of_le_one_left hu (Slot.scale_le_one _ _))

include hO in
theorem delay (hi : Invariant F (Flow.value F.cost F.period_pos o η.width)) :
    Gap.Fan.outer h o d O = probe h o (delayed F d O) := by
  have ht : Initial.Tested (probe h o (delayed F d O)) := ⟨_,fun _ => rfl⟩
  apply ContinuousLinearMap.ext
  exact congrFun ((Gap.Fan.outer_tested h o d O).ext_point η ht (fun w => by
    rw [Gap.Fan.outer,ContinuousLinearMap.comp_apply,Initial.Window.shrink_point,probe,
      Slot.pairing_point,Slot.pairing_point,F.put_slice]
    have hd := outside h d hO
    refine (hi (0,scale F d) _ _ (hd.join h.fit.one w)
      (hO.join h.fit.one (Initial.Window.reduced h d w)) ?_).symm
    have he : act (0,scale F d) = Item.scale (scale F d) := by
      funext x
      rw [act]
      cases x <;> simp [Placement.shift,Item.scale]
    rw [nodes_join,Finset.image_union,delayed,restore,nodes_join,Initial.Window.reduced,nodes_scale,he]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Motion

/-! Move all locations and both reference lengths before evaluating the actual program. The scaled reader uses the same linear functional on the original word algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure

open Network Network.Flow Network.Flow.Mark WordJet
open Critical (Spacing)
open Reconcile.Dynamic (state dual erase packet rule evaluates pairing)
open Flow.Mark.Book (motion sphere)
open scoped Classical

variable {κ : Type} {F : Frame κ} (b : Book κ) (L : Space Direction →ₗ[Direction] Direction)
    (a B : Spacing) {v : Flow.Family} {t : F.Tone}

open Flow.Mark.Tree (nodes nodes_scale)
open Flow.Slot (shrinkBy)

variable [Fintype κ] [DecidableEq κ]

theorem transported (hf : Fit F) (hv : Legal F.protect F.ratio.val v.2) :
    Flow.Mark.move Direction a (state b (scaled L a) (dual b (scaled L a)) F v) =
      state b L (dual b L) F (shrinkBy a v) := by
  have h := evaluates b (scaled L a) (dual b (scaled L a)) hf hv
  have hh := h.image (Flow.Mark.move Direction a).toMonoidHom
    (R' := rule b L (dual b L) F.ratio) (Flow.Mark.Tree.scale_injective a)
    (Flow.Mark.Tree.within_scale a) (fun i _ => move_rule b L a F.ratio i)
  rw [← nodes_scale] at hh
  exact hh.unique (evaluates b L (dual b L) hf ((legal_scale _ _).mpr hv)) hf.one F.ratio_ge

def unit (F : Frame κ) (v : Flow.Family) :=
  Flow.step F.period F.period_pos (Flow.period F.ratio.val F.period v)

omit [Fintype κ] [DecidableEq κ] in
theorem restore (F : Frame κ) (v : Flow.Family) :
    shrinkBy (unit F v) (Flow.shrink F.ratio.val F.period F.period_pos v) = v := by
  let c := Flow.step F.period F.period_pos (-(Flow.period F.ratio.val F.period v))
  have hc : unit F v * c = Frame.unit.2 :=
    Subtype.ext (by
      change F.period^Flow.period F.ratio.val F.period v *
        F.period^(-(Flow.period F.ratio.val F.period v)) = 1
      rw [zpow_neg,mul_inv_cancel₀ (zpow_pos F.period_pos _).ne'])
  change shrinkBy _ (shrinkBy c v) = _
  rw [scale_scale,hc]
  exact Sigma.ext rfl (heq_of_eq (funext fun i => scale_one one_pos (v.2 i)))

theorem finish (hf : Fit F)
    (ht : t.val.val = Flow.shrink F.ratio.val F.period F.period_pos v) :
    let L' := scaled L (unit F v)
    (Contact.code b t).finish PowerSeries.C (Contact.fill b t (Reconcile.Dynamic.physical b L' t)) =
      L (state b L (dual b L) F v) := by
  dsimp only
  rw [Reconcile.Dynamic.finish,scaled_apply,transported b L _ hf t.val.property.1,ht,restore]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end

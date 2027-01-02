module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Scope.Witness

/-! A label is already in the reference period. Its stored size
alone supplies the starting scope for an unshifted observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Extent

open Network
open Network.Flow (Frame)
open scoped Classical

variable {κ : Type} {F : Frame κ} {B : ℝ}

theorem initial (t : F.Tone) (ht : F.size t ≤ B) : Measure.Scope t t 0 0 t.val.val B := by
  have h := t.val.property.2
  have hp : Flow.period F.ratio.val F.period t.val.val = 0 := by
    refine Int.floor_eq_zero_iff.mpr ⟨Real.logb_nonneg F.period_gt h.1,?_⟩
    exact (Real.logb_lt_iff_lt_rpow F.period_gt (zero_lt_one.trans_le h.1)).mpr
      (h.2.trans_eq (Real.rpow_one _).symm)
  refine ⟨(Flow.shrink_label F.period_pos F.period_gt t.val).symm,ht,?_,?_⟩
  · rw [hp,add_zero,Int.cast_zero,abs_zero]
    exact (F.size_nonneg t).trans ht
  rw [hp,add_zero,zpow_zero,one_smul,zero_add,Flow.Room.radial_zero]
  exact (Real.exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Extent
end

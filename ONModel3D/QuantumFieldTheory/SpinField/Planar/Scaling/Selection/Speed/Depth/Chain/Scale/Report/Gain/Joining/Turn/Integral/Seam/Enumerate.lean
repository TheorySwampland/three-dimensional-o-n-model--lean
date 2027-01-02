module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Legal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Weight

/-! Recover the unique matching of individual items only inside a legal word. No matching of the external template list is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam

open Network Network.Flow Finset
open Mark.Tree (nodes mem_nodes)
open scoped Classical

variable {κ : Type} {F : Frame κ} {w v : Flow.Family}

theorem enumerate (R : Rigid) (hf : Fit F) (hw : Legal F.protect F.ratio.val w.2)
    (hv : Legal F.protect F.ratio.val v.2) (he : (nodes w).image R.item = nodes v) :
    ∃ e : Fin w.1 ≃ Fin v.1, ∀ i, R.item (w.2 i) = v.2 (e i) := by
  have h (i : Fin w.1) : ∃ j, v.2 j = R.item (w.2 i) := by
    apply mem_nodes.mp
    rw [← he]
    exact mem_image.mpr ⟨_,mem_nodes.mpr ⟨i,rfl⟩,rfl⟩
  choose f h using h
  have hi : Function.Injective f := by
    intro i j hij
    apply Mark.Tree.injective hf.one F.ratio_ge (R.legal (w := w) hw)
    exact (h i).symm.trans ((congrArg v.2 hij).trans (h j))
  have hs : Function.Surjective f := by
    intro j
    have hj : v.2 j ∈ (nodes w).image R.item := he.symm ▸ mem_nodes.mpr ⟨j,rfl⟩
    obtain ⟨y,hy,he'⟩ := mem_image.mp hj
    obtain ⟨i,rfl⟩ := mem_nodes.mp hy
    exact ⟨i,Mark.Tree.injective hf.one F.ratio_ge hv ((h i).trans he')⟩
  exact ⟨Equiv.ofBijective f ⟨hi,hs⟩,fun i => (h i).symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam
end

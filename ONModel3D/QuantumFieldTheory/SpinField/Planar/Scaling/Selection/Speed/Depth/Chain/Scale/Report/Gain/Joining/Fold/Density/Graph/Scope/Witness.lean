module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Scope.Center

/-! Check all three bounds for a shifted physical diagram from
its expense and any one actual item, even when its clock is signed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Extent

open Network Real
open Network.Flow (Frame)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ : Type} {F : Frame κ} {B W : ℝ} {a : ℤ} {x : Point 2}
    {t t₀ : F.Tone} {v : Flow.Family}

theorem witness (hB : 0 ≤ B) (hW : 1 ≤ W)
    (ht : t.val.val = Flow.shrink F.ratio.val F.period F.period_pos v)
    (he : Flow.expense F.ratio.val v.2 ≤ B*W)
    (i : Fin v.1) (hl : exp (-(B*W)) ≤ F.period^a * (v.2 i).first)
    (hu : F.period^a * (v.2 i).first ≤ exp (B*W))
    (hx : radius (x + F.period^a • (v.2 i).center - Limb.origin t₀) ≤ exp (B*W)) :
    Measure.Scope t₀ t x a v (bound F B * W) := by
  have hs : F.size t ≤ B*W := by
    unfold Frame.size
    rw [ht]
    exact (Flow.expense_scale _ _).trans_le he
  obtain ⟨j,hj,hc⟩ := rescaled ht a i
  have hr := (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hs
    (Tree.scope_pos F).le))).trans (Tree.first_lower t j)
  have hr' := ((t.val.val.2 j).first_le F.ratio_ge).trans
    ((Flow.last_le_breadth _ _ j).trans t.val.property.2.2.le)
  rw [← hj] at hl hu
  rw [← hc] at hx
  obtain ⟨hd,hp⟩ := period F hB hW hr hr' hl hu
  exact ⟨ht,hs.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hW)),hd,
    nearby hB hW (origin t j) hp hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Extent
end

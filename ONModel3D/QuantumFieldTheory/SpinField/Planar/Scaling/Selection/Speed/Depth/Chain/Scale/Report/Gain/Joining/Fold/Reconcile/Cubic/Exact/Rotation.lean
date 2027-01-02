module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Exact.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Turn

/-! The two actual averaged lists use the same orthogonal action, including
when the low eigenspace has repeated angular degrees. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic.Exact

open Network Network.Flow
open Network.Eliminate (Label low averaged turnList turnList_averaged)
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical RealInnerProductSpace

variable {κ : Type} [Fintype κ] {Q : FieldLaw 2} {Δ p : ℝ}
    (s : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ p))
    {b : Mark.Book κ} {c : κ → Label b.lo b.hi →₀ ℝ}
    {d : κ → Mobius.Table.Outside →₀ ℝ}

theorem averaged_rotation (hc : b.left = averaged s.system s.orthogonal e c)
    (hd : b.right = averaged s.system s.orthogonal e d) (a : Group3) :
    Rotation b a (Reconcile.Projection.rotation s e a) := by
  refine ⟨Reconcile.Projection.rotation_orthogonal s e a,?_,?_⟩
  · intro k
    simp only [hc,Reconcile.Projection.rotation_apply]
    exact turnList_averaged s.system s.orthogonal e c a k
  intro k
  simp only [hd,Reconcile.Projection.rotation_apply]
  exact turnList_averaged s.system s.orthogonal e d a k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic.Exact
end

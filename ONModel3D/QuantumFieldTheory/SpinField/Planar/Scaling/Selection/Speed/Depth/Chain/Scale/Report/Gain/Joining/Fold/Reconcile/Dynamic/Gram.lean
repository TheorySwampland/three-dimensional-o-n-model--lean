module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Dynamic.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Wall

/-! The word substitution and the wall matrices recover the exact contact program. The dual at one sphere is computed only from the pairing at that sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Dynamic

open Network Network.Flow Network.Flow.Mark WordJet PowerSeries
open Flow.Mark.Book (sphere)
open Contact (Words Gates)
open scoped Classical

variable {κ : Type} (b : Book κ) (L : Space Direction →ₗ[Direction] Direction)
    {F : Frame κ} (t : F.Tone)

def physical (u : Words t) : Direction :=
  L ((u.map (token Direction ∘ b.labels F.ratio (Flow.Mark.Tree.data t.val.val))).prod)

def pairing (q : Sphere) : Matrix κ κ Direction :=
  Matrix.of fun i j => L (b.rear Direction q i * b.front Direction q j)

variable [Fintype κ] [DecidableEq κ]

def dual (q : Sphere) : Matrix κ κ Direction := Arm.inverse (pairing b L q)

omit [Fintype κ] [DecidableEq κ] in
theorem local_pairing (i : Diagram.Chain (Contact.form t)) (j : ℕ) :
    (Contact.wall b t i j).matrix C (physical b L t) =
      pairing b L (sphere F.ratio ((Flow.Mark.Tree.data t.val.val).2 i) j) := by
  ext a c : 1
  exact b.matrixAt_apply L F (Flow.Mark.Tree.data t.val.val) i j a c

theorem slots :
    Contact.fill b t (physical b L t) = Source.slot L
      (token Direction ∘ b.labels F.ratio (Flow.Mark.Tree.data t.val.val))
      (gate (dual b L) F.ratio (Flow.Mark.Tree.data t.val.val)) := by
  funext v
  rcases v with u | ⟨i,j,a,c⟩
  · exact (Source.slot_open _ _ _ _).symm
  rw [Contact.fill,local_pairing]
  rfl

theorem finish :
    (Contact.code b t).finish C (Contact.fill b t (physical b L t)) =
      L (state b L (dual b L) F t.val.val) := by
  rw [slots,state,Source.finish]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Dynamic
end

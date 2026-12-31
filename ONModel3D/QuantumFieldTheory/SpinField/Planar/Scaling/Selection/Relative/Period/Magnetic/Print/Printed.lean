module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Print.Inverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Change

/-! Transport of wall inverses and closed cut programs under a moment-preserving change of scalars. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Print

open Network.Flow
open Network.Flow.Mark
open Network.Flow.Mark.Book (key apply_entry)
open Speed.Depth.Radial.Magnetic.Word
open MvPowerSeries Matrix
open scoped Classical

variable {κ R J : Type} [Fintype κ] [CommRing R] [Algebra ℝ R]
    [CommRing J] [Algebra ℝ J] {F : Network.Flow.Frame κ}
    {L : Space R →ₗ[R] R} {U : Space J →ₗ[J] J} {φ : R →+* J}


variable {b : Book κ} {D : Module.End R (κ → R)} {s : Network.Diagram.Shape}

omit [Fintype κ] in
theorem Aligned.wall (h : Aligned φ L U) (b : Book κ) (F : Network.Flow.Frame κ)
    (x : Network.Diagram.Data s) (i : Network.Diagram.Chain s) (m : ℕ) :
    (b.matrixAt L F x i m).map φ = b.matrixAt U F x i m := by
  ext k l
  simp only [Book.matrixAt,Cut.Wall.matrix,Cut.Program.mean,Matrix.map_apply,Matrix.of_apply,
    map_sum,map_mul,h.scalar,h.product]

theorem Aligned.matrix [DecidableEq κ] (h : Aligned φ L U) (he : F.ends = b.ends)
    (hd : ∀ y, gram F L (D y) = y) (hc : Similar U)
    (x : Network.Diagram.Data s) (i : Network.Diagram.Chain s) (m : ℕ) :
    (b.matrixAt L F x i m).map φ * (Matrix.of (Book.entry D)).map φ = 1 := by
  have hv : (Matrix.of (Book.entry D)).map φ = Matrix.of (Book.entry (change φ D)) := by
    ext k l
    exact (change_entry φ D k l).symm
  rw [h.wall,hv]
  exact Book.matrix (L := U) (D := change φ D) (F := F) he (h.dual hd) hc x i m

theorem Aligned.slot (h : Aligned φ L U) {α : Type} (f : α → Leg) (D : Module.End R (κ → R))
    (z : Cut.Slot α (Cut.Key s κ)) :
    φ (Cut.Free.slot L f (key D) z) = Cut.Free.slot U f (key (change φ D)) z := by
  cases z with
  | inl w => exact h.product f w
  | inr j => exact (change_entry φ D _ _).symm

theorem Aligned.printed (h : Aligned φ L U) {X : Family → R} (hp : b.Printed L D F X) :
    b.Printed U (change φ D) F (φ ∘ X) := by
  intro w hw ht
  rw [Function.comp_apply,hp w hw ht,Cut.Program.finish_eq_sum,Cut.Program.finish_eq_sum]
  simp only [map_sum,map_mul,map_prod,h.scalar,h.slot]

def canonical (b : Book κ) (F : Network.Flow.Frame κ) (L : Space R →ₗ[R] R) (D : Module.End R (κ → R))
    (w : Family) :=
  (b.code F w).finish (algebraMap ℝ R)
    (Cut.Free.slot L (b.labels F.ratio (Tree.data w)) (key D))

theorem canonical_printed (b : Book κ) (F : Network.Flow.Frame κ) (L : Space R →ₗ[R] R)
    (D : Module.End R (κ → R)) : b.Printed L D F (canonical b F L D) := fun _ _ _ => rfl

theorem same {X Y : Family → R} (h : b.Printed L D F X) (g : b.Printed L D F Y)
    {w : Family} (hw : Legal F.protect F.ratio.val w.2) (ht : F.Tuned w) : X w = Y w :=
  (h w hw ht).trans (g w hw ht).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Print
end

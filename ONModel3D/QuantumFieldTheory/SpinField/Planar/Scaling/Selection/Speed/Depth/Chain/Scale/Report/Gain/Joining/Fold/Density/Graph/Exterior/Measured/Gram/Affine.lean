module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Dynamic.Gram
import Mathlib.Tactic.Abel

/-! Transport the physical reader to an arbitrary sphere. The order of composition keeps the old center fixed while each template uses its own scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Gram

open Network Network.Flow Finset WordJet
open Flow.Mark (Space Book affine placeLeg)
open Flow.Mark.Book (sphere)
open Reconcile.Dynamic (state dual erase packet pairing)
open scoped Classical Matrix

variable {κ : Type} (b : Book κ)
    (L : Space Direction →ₗ[Direction] Direction) (g q : Sphere)
    (X : Space Direction)


def position (g q : Sphere) : Sphere := (g.1 + g.2.val • q.1,g.2*q.2)

def localize : Space Direction →ₗ[Direction] Direction :=
  L.comp (affine Direction g).toLinearMap

theorem localize_apply : localize L g X = L (affine Direction g X) := rfl

theorem origin : position g Frame.unit = g := by
  refine Prod.ext ?_ (Subtype.ext ?_)
  · change g.1 + g.2.val • (0 : QFTInfra.Foundation.Point 2) = _
    rw [smul_zero,add_zero]
  change g.2.val * 1 = _
  rw [mul_one]

theorem shell (B : Critical.Spacing) (n : ℕ) :
    position g (sphere B q n) = sphere B (position g q) n :=
  Prod.ext rfl (Subtype.ext (mul_assoc g.2.val q.2.val (B.val^n)).symm)

theorem resized (B : Critical.Spacing) :
    position g (resize B q) = resize B (position g q) :=
  Prod.ext rfl (Subtype.ext (mul_left_comm g.2.val B.val q.2.val))

theorem compose :
    affine Direction g (affine Direction q X) = affine Direction (position g q) X := by
  refine Flow.Mark.token_ext (U := (affine Direction g).comp (affine Direction q))
    (V := affine Direction (position g q)) ?_ X
  intro i
  rw [AlgHom.comp_apply,Flow.Mark.affine_token,Flow.Mark.affine_token,Flow.Mark.affine_token]
  refine congrArg (Flow.Mark.token Direction) (Prod.ext ?_ (Prod.ext (Subtype.ext ?_) rfl))
  · simp only [placeLeg,position,smul_add,spacing_mul,mul_smul,add_assoc]
  exact (mul_assoc g.2.val q.2.val i.2.1.val).symm

theorem front (i : κ) :
    affine Direction g (b.front Direction q i) = b.front Direction (position g q) i := by
  rw [← b.affine_front Direction q,compose,b.affine_front]

theorem rear (i : κ) :
    affine Direction g (b.rear Direction q i) = b.rear Direction (position g q) i := by
  rw [← b.affine_rear Direction q,compose,b.affine_rear]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Gram
end

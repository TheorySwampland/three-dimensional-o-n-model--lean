module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Gram.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Reader
import Mathlib.Tactic.Abel

/-! The affine substitution commutes with the measured functional on all words, including repeated labels. -/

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


variable {Ω : Type} (V : Flow.Mark.Leg → Ω → Direction)

theorem place :
    Limb.place V (affine Direction g X) = Limb.place (V ∘ placeLeg g) X := by
  induction X using AddMonoidAlgebra.induction_on with
  | of w =>
    change Limb.place V (affine Direction g (AddMonoidAlgebra.single w 1)) =
      Limb.place (V ∘ placeLeg g) (AddMonoidAlgebra.single w 1)
    rw [Flow.Mark.affine_single,Limb.place_single,Limb.place_single,Multiset.map_map]
  | add _ _ h₁ h₂ => rw [map_add,map_add,map_add,h₁,h₂]
  | smul _ _ h => rw [map_smul,map_smul,map_smul,h]

theorem reader [Fintype Ω] (Q : TreeJet.Model Ω) :
    localize (Limb.reader Q V) g = Limb.reader Q (V ∘ placeLeg g) := by
  refine LinearMap.ext fun X => ?_
  rw [localize_apply,Limb.reader_apply,Limb.reader_apply,place]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Gram
end

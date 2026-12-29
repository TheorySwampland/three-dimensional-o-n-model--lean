module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Truncation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Translation.Slot

/-! Translate an entire point configuration after taking
a common measurable cutoff in the two Gram integrals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical.Translation

open Critical Filter MeasureTheory Stress
open QFTInfra.Foundation (Point Config)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net.Window (Atom raw unitTest unit_apply unit_interior unplace placed radial)
open Stress.Shear.Net.Law (localSpace_eq_punctured product_ae)
open Critical.Interaction (radius)
open scoped RealInnerProductSpace Topology Classical

variable {Q : FieldLaw 2} {Δ : ℝ} {r R : Spacing} {u : Point 2} {a : Block}
    (s : Field.Radial.System Q Δ)

open Stress.Shear.Net.Packet (gram value)

theorem change_variables {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {F G : Config 2 n → E}
    (hf : StronglyMeasurable F) (hg : StronglyMeasurable G)
    (hi : Integrable (gram F F)) (hj : Integrable (gram G G)) (p : Config 2 n)
    (v : E) (he : ∀ᵐ x, ⟪v,F x⟫ = ⟪v,G (x+p)⟫) :
    ⟪v,value volume F⟫ = ⟪v,value volume G⟫ := by
  have ht : MeasurePreserving (MeasurableEquiv.addRight p) :=
    measurePreserving_add_right volume p
  exact Truncation.equal hf hg hi hj _ ht v he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical.Translation
end

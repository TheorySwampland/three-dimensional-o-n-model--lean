module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Expansion.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Splitting.Diagonal

/-! # Exact fixed-width translation of the two sampled endpoints -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open ConstructiveQFT.Model.Ising3D.ScalingLimit (translationSite)
open scoped Topology

theorem translationSite_add_position (a : Spacing) (x : Point 2) (u : Site) :
    translationSite a.val (x + position a u) = translationSite a.val x + u := by
  funext i
  simp only [translationSite, Pi.add_apply, position, add_div, mul_div_cancel_left₀ _ a.property.ne',
    Int.floor_add_intCast]

theorem translationSite_sub_position (a : Spacing) (x : Point 2) (u : Site) :
    translationSite a.val (x - position a u) = translationSite a.val x - u := by
  funext i
  simp only [translationSite, Pi.sub_apply, position, sub_div, mul_div_cancel_left₀ _ a.property.ne',
    Int.floor_sub_intCast]

/-- At this mesh both displacements are exact lattice vectors. The half-open
cell convention therefore gives the very same sites even on cell faces. -/
theorem splitSites_translate {n : ℕ} (t : Spacing) (R : ℕ+) (j : Fin 3) (s : Bool)
    (Y : Config 2 (n+1)) :
    let a := ratioMesh t R
    let v := (Real.sqrt 2 * t.val) • faceDirection j s
    splitSites R j s (translationSite a.val ∘ Y) =
      translationSite a.val ∘ Fin.cons (Y 0 + v) (Fin.cons (Y 0 - v) (Fin.tail Y)) := by
  have he := position_offset (ratioMesh t R) R.val j s
  rw [mul_assoc, Stencil.mesh_mul] at he
  dsimp only
  rw [← he, Fin.comp_cons, Fin.comp_cons, translationSite_add_position, translationSite_sub_position]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid
end

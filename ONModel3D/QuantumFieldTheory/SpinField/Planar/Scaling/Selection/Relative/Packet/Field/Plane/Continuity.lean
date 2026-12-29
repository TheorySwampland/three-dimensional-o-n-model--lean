module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Translation.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Continuity.Dense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Motion

/-! Strong continuity of the pullback by field translations.
The compact magnetic words control the ambient Hilbert space through
its local cylinder density and the isometry of the action. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane

open Critical MeasureTheory Filter Stress
open QFTInfra.Foundation (Point)
open Equator.Rigid (normalizedLaw)
open Stress.Multiple.Expansion.Window (Block placeTest placeTest_apply)
open Current.Lattice.Unique (place_continuous)
open Annulus.Symmetry.Physical.Translation (shift shift_raw test)
open scoped Topology Classical

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ)

theorem strong_move {x : ℕ → Point 2} (hx : Tendsto x atTop (𝓝 0))
    (F : Radial.Ambient Q) :
    Tendsto (fun n => Lp.compMeasurePreservingₗᵢ ℝ (Annulus.move (x n))
      (Annulus.move_preserving s.normalized (x n)) F) atTop (𝓝 F) := by
  refine strong_of_raw s (fun n => shift s (x n)) ?_ F
  intro a ha
  let r : Spacing := ⟨1,one_pos⟩
  have ht (u : Point 2) : a.place Δ r u = a.map (test u) := by
    have he : placeTest Δ r u ∘ a.f = test u ∘ a.f := by
      funext i
      apply SchwartzMap.ext
      intro y
      rw [Function.comp_apply,placeTest_apply]
      change (1:ℝ)^(Δ-3) * a.f i ((Scaling.Dilation.space r).symm (y-u)) = a.f i (y-u)
      rw [Real.one_rpow,one_mul]
      apply congrArg (a.f i)
      apply (Scaling.Dilation.space r).injective
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact (one_smul ℝ _).symm
    simp only [Block.place,Block.map,he]
  have hzero : a.map (test 0) = a := by
    have he : test 0 ∘ a.f = a.f := by
      funext i
      apply SchwartzMap.ext
      intro y
      change a.f i (y-0) = a.f i y
      rw [sub_zero]
    simp only [Block.map,he]
  have hh := ((place_continuous s.regular.products s.moments s.normalized ha r).tendsto 0).comp hx
  simpa only [Function.comp_def,ht,hzero,shift_raw] using! hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end

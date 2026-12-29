module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.Projection

/-! The exterior reading on a round sphere admits an interior
representative at the same radius. Both ordinary norms refer to
the same law, including for limits of overlapping magnetic words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior

open Critical MeasureTheory QFTInfra.Foundation Stress
open Uniqueness.Rank.Radial.Wall.Read (space)
open Selection.Letter.Packet.Field.Radial
open Stress.Shear.Net
open Stress.Shear.Net.Window (Atom reflected placed radial)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : System Q Δ) (x : Point 2) (r : Spacing)

def place (a : Atom) : interior Q x r := by
  refine ⟨placed s.regular.products Δ x r a,?_⟩
  change placed s.regular.products Δ x r a ∈ localSpace (normalizedLaw Q) x r.val
  rw [Window.placed_total s.regular s.moments Δ x r]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a,rfl⟩)

theorem back (Y : exterior s x r) :
    ∃ X : interior Q x r, ‖X‖ ≤ ‖Y‖ ∧ inward s x r X = outward s x r Y := by
  let _ : CompleteSpace ↥(interior Q x r) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let f := reflected s.regular.products Δ x r
  let g := placed s.regular.products Δ x r
  let v := fun a : Atom => Window.radial (normalizedKernel Q) Δ a.val
  have he : exterior s x r = (Submodule.span ℝ (Set.range f)).topologicalClosure := rfl
  have hi (a b) : ⟪f a,f b⟫ = ⟪f a,f b⟫ := rfl
  have hg (a b) : ⟪g a,g b⟫ = ⟪f a,f b⟫ :=
    (Window.reflected_isometry _ s.normalized x r a b).symm
  have hc (a b) : ⟪place s x r a,place s x r b⟫ = ⟪f a,f b⟫ := hg a b
  let B := Stress.Shear.Net.Packet.linear he (place s x r)
  refine ⟨B Y,Stress.Shear.Net.Packet.linear_norm he hi hc Y,?_⟩
  refine (Stress.Shear.Net.Packet.inclusion_dense he).induction_on
    (p := fun y => inward s x r (B y) = outward s x r y) Y
    (isClosed_eq (by fun_prop) (by fun_prop)) fun p => ?_
  change inward s x r (Stress.Shear.Net.Packet.linear he (place s x r)
    (Stress.Shear.Net.Packet.inclusion he p)) =
    Stress.Shear.Net.Packet.linear he v (Stress.Shear.Net.Packet.inclusion he p)
  rw [Stress.Shear.Net.Packet.linear_apply he hi hc,
    Stress.Shear.Net.Packet.linear_apply he hg (cross_reverse s x r)]
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (p i • ·) (inward_single s x r (place s x r i) i rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior
end

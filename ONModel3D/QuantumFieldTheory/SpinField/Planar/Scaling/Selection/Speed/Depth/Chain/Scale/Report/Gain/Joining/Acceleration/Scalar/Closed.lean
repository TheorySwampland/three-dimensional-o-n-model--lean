module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Tower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Flat.Sustain

/-! A closed symmetry condition on the real slice is still
closed inside the complex trajectory space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar

open Filter
open scoped Topology

open Complex
open scoped ComplexConjugate

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def image (P : AddSubgroup E) : AddSubgroup (Hull E) where
  carrier := {z | ∃ x ∈ P, embed E x = z}
  zero_mem' := ⟨0,P.zero_mem,map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y,P.add_mem hx hy,map_add _ _ _⟩
  neg_mem' := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨-x,P.neg_mem hx,map_neg _ _⟩

theorem image_iff {P : AddSubgroup E} {z : Hull E} :
    z ∈ image P ↔ real E z ∈ P ∧ imag E z = 0 := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨by rwa [real_embed],imag_embed _⟩
  rintro ⟨hx,hy⟩
  refine ⟨real E z,hx,?_⟩
  simpa only [hy,map_zero,smul_zero,add_zero] using decompose z

theorem image_closed {P : AddSubgroup E} (h : IsClosed (P : Set E)) :
    IsClosed (image P : Set (Hull E)) := by
  have he : (image P : Set (Hull E)) = (real E ⁻¹' (P : Set E)) ∩ {z | imag E z = 0} :=
    Set.ext fun _ => image_iff
  rw [he]
  exact (h.preimage (real E).continuous).inter (isClosed_eq (imag E).continuous continuous_const)

theorem sustains {d : Data E F} {P : AddSubgroup E} {Q : AddSubgroup F}
    (h : Sustains d P Q) : Sustains (tower d) (image P) (image Q) := by
  constructor
  · rintro j _ ⟨x,hx,rfl⟩
    exact ⟨_,h.read j x hx,(extend_embed _ _).symm⟩
  · rintro j _ ⟨x,hx,rfl⟩
    exact ⟨_,h.insert j x hx,(extend_embed _ _).symm⟩
  · rintro j _ ⟨x,hx,rfl⟩
    refine ⟨_,h.forward j x hx,?_⟩
    change _ = extend (d.A j) (extend (d.S j) (embed F x))
    rw [extend_embed,extend_embed]
  · rintro j _ ⟨x,hx,rfl⟩
    exact ⟨_,h.back j x hx,(extend_embed _ _).symm⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,h.menu x hx,(extend_embed _ _).symm⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar
end

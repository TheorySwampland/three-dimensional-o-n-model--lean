module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Zero.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Finite.Atom
public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Reflection.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Component

/-! # Sampling a field on the two sides of a lattice mirror -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sample

open Critical MeasureTheory Scaling Strong Strong.Magnetic
open Selection.Letter.Packet.Field.Plane
open StatisticalMechanics CenterPlane Stiffness.Markov
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeTimeReflection)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)

variable {S : LatticeFamily} {X : Field 2 → ℝ}

def turn : SpinConfiguration 2 → SpinConfiguration 2 := reindex (mirror 0 0)

theorem mirror (hS : IsRawField S) (z : Spacing → Spacing) (a : Spacing)
    (σ : SpinConfiguration 2) :
    Mesh.field S z a (turn σ) = zeroMirror (Mesh.field S z a σ) := by
  have he : axisReflection 0 0 = ⇑latticeTimeReflection := by
    funext x i
    by_cases hi : i = 0 <;> simp [axisReflection,latticeTimeReflection,hi]
  have ht : turn σ = σ ∘ latticeTimeReflection := by
    change σ ∘ axisReflection 0 (2*0) = _
    rw [mul_zero,he]
  apply ContinuousLinearMap.ext
  intro f
  conv_lhs => rw [← sum_component_project f,map_sum]
  conv_rhs => rw [← sum_component_project f,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ht]
  exact (Layer.Match.Sphere.Reflection.sample_reflect hS z a σ i (projectTest i f)).symm.trans
    (zeroMirror_component (Mesh.field S z a σ) i (projectTest i f)).symm

private theorem observed_sample (hS : IsRawField S) (z : Spacing → Spacing) (a : Spacing)
    {U : Set (QFTInfra.Foundation.Point 2)} {T : Set Site}
    (h : Measurable[info U] X) (ht : ∀ x, location a x ∈ U → x ∈ T) :
    StronglyMeasurable[observed 2 T] (X ∘ Mesh.field S z a) := by
  have hm : Measurable X := h.mono (info_le _) le_rfl
  refine (measurable_observed (hm.comp (show Measurable (Mesh.field S z a)
    from (lattice_scaled hS z a).1)) ?_).stronglyMeasurable
  intro σ τ he
  exact local_lattice hS z a h fun x hx => he x (ht x hx)

theorem lower (hS : IsRawField S) (z : Spacing → Spacing) (a : Spacing)
    (h : Measurable[info (Projection.lower normal 0)] X) :
    StronglyMeasurable[observed 2 (Stiffness.Markov.lower 0 0)] (X ∘ Mesh.field S z a) := by
  refine observed_sample hS z a h ?_
  intro x hx
  change a.val * (x 0 : ℝ) < 0 at hx
  change x 0 ≤ (0:ℤ)
  exact_mod_cast (neg_of_mul_neg_right hx a.property.le).le

theorem upper (hS : IsRawField S) (z : Spacing → Spacing) (a : Spacing)
    (h : Measurable[info (Projection.upper normal 0)] X) :
    StronglyMeasurable[observed 2 (Stiffness.Markov.upper 0 0)] (X ∘ Mesh.field S z a) := by
  refine observed_sample hS z a h ?_
  intro x hx
  change 0 < a.val * (x 0 : ℝ) at hx
  change (0:ℤ) ≤ x 0
  exact_mod_cast (pos_of_mul_pos_right hx a.property.le).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sample
end

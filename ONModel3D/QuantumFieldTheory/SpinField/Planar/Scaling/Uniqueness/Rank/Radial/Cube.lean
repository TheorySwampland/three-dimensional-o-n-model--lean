module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Cube.Isometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Word

/-! On each magnetic cluster space the lattice cube group acts by real
linear isometries and preserves the heat operator. The spatial action
on words does not depend on the choice of a cluster law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Cube

open Critical MeasureTheory Thermal Stress Stress.Insertion.Radial
open NonGaussian (betaChi)
open scoped InnerProductSpace

theorem word_unit_time (g : Element) (a : Word) :
    word g (unit_time.word a) = unit_time.word (word g a) :=
  word_shrink g unit_time a

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Δ : ↥(clusterLaws ν S p) → ℝ} {σ : ↥(clusterLaws ν S p) → Crossing.Spectrum}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (d : ∀ x : ↥(clusterLaws ν S p), Bond.Radial x.val (Δ x) (σ x))
    (x : ↥(clusterLaws ν S p))

include hν hS hp d

theorem conformal : (magneticExtension (d x).K).IsConformal (fun _ => Δ x) := by
  obtain ⟨u,hu⟩ := (realizes_iff hν hS hp).mp x.property
  exact Dose.Sphere.conformal (d x) hν hS hp hu

theorem gram (g : Element) (a b : Word) :
    ⟪atom d x (word g a),atom d x (word g b)⟫_ℝ = ⟪atom d x a,atom d x b⟫_ℝ :=
  inner_word (conformal hν hS hp d x) g a b

def act : Element →* (H d x ≃ₗᵢ[ℝ] H d x) :=
  representation (conformal hν hS hp d x)

theorem act_atom (g : Element) (a : Word) :
    act hν hS hp d x g (atom d x a) = atom d x (word g a) :=
  representation_vector (conformal hν hS hp d x) g a

theorem act_one (v : H d x) : act hν hS hp d x 1 v = v := by
  rw [map_one]
  rfl

theorem act_mul (g h : Element) (v : H d x) :
    act hν hS hp d x (g * h) v = act hν hS hp d x g (act hν hS hp d x h v) := by
  rw [map_mul]
  rfl

theorem act_flow (g : Element) {t : ℝ} (ht : UnitRadius t) (v : H d x) :
    act hν hS hp d x g (flow (magneticExtension (d x).K) (Δ x) t v) =
      flow (magneticExtension (d x).K) (Δ x) t (act hν hS hp d x g v) := by
  obtain ⟨u,hu⟩ := (realizes_iff hν hS hp).mp x.property
  exact representation_flow (conformal hν hS hp d x) (Dose.Sphere.orbit (d x) hν hS hp hu) ht g v

theorem act_step (g : Element) (v : H d x) :
    act hν hS hp d x g (step d x v) = step d x (act hν hS hp d x g v) :=
  act_flow hν hS hp d x g unit_time v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Cube
end

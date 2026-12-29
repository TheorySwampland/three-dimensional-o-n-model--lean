module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Move.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Functions.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Mirror.Shift

/-! The affine reflection through the middle of two adjacent layers
acts on both magnetic components with the same reflected test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane

open Critical Reference MeasureTheory Stress
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Recovery.Letter.Restart.Symmetry (point spin spin_component)
open Meet.Restart.Tagged.Omit (transform spatial internal)
open Equator.Rigid (normalizedLaw)

def mirrorField : Field 2 → Field 2 :=
  transform reflect ∘ Annulus.move (embed (site 1 0))

def mirrorTest (f : SpinTest 2) : SpinTest 2 :=
  SchwartzMap.compSubConstCLM ℝ (embed (site 1 0)) (spatial reflect.1 (internal reflect.2 f))

theorem mirror_apply (ω : Field 2) (f : SpinTest 2) : mirrorField ω f = ω (mirrorTest f) := rfl

theorem mirror_point (x : Point 2) :
    (point reflect.1).symm (x - embed (site 1 0)) = Collision.Mirror.point (1/2) x := by
  funext i
  rw [Collision.Mirror.point_apply]
  change (if decide (i = 0) then -((x - embed (site 1 0)) i)
    else (x - embed (site 1 0)) i) = _
  cases i using Fin.cases <;> simp [embed,sub_eq_add_neg,add_comm]

theorem mirror_test_apply (f : SpinTest 2) (x : Point 2) :
    mirrorTest f x = f (Collision.Mirror.point (1/2) x) := by
  change spin reflect.2 (f ((point reflect.1).symm (x - embed (site 1 0)))) = _
  rw [mirror_point]
  conv_lhs => rw [← sum_component_project f,sum_apply,map_sum]
  conv_rhs => rw [← sum_component_project f,sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  let y := projectTest (N := 2) j f
  let z := Collision.Mirror.point (1/2) x
  change spin reflect.2 (componentTest (N := 2) j y z) = componentTest (N := 2) j y z
  rw [spin_component reflect.2 j y z]
  exact one_smul ℝ _

theorem mirror_component (ω : Field 2) (i : Fin 2) (f : RealTest) :
    mirrorField ω (componentTest i f) =
      ω (componentTest i (Collision.Mirror.reflect (1/2) f)) := by
  rw [mirror_apply]
  apply congrArg ω
  apply SchwartzMap.ext
  intro x
  rw [mirror_test_apply]
  rfl

theorem mirror_twice (ω : Field 2) : mirrorField (mirrorField ω) = ω := by
  apply ContinuousLinearMap.ext
  intro f
  rw [mirror_apply,mirror_apply]
  exact congrArg ω (SchwartzMap.ext fun x => by
    rw [mirror_test_apply,mirror_test_apply,Collision.Mirror.point_involutive _ x])

theorem mirror_move (y : Tangent) (ω : Field 2) :
    mirrorField (Annulus.move (embed (site 0 y)) ω) =
      Annulus.move (embed (site 0 y)) (mirrorField ω) := by
  apply ContinuousLinearMap.ext
  intro f
  let a := embed (site 0 y)
  change ω (SchwartzMap.compSubConstCLM ℝ a (mirrorTest f)) =
    ω (mirrorTest (SchwartzMap.compSubConstCLM ℝ a f))
  apply congrArg ω
  apply SchwartzMap.ext
  intro x
  change mirrorTest f (x-a) = _
  rw [mirror_test_apply,mirror_test_apply]
  change _ = f (Collision.Mirror.point (1/2) x - a)
  apply congrArg f
  funext i
  rw [Collision.Mirror.point_apply,Pi.sub_apply,Pi.sub_apply,Collision.Mirror.point_apply]
  by_cases hi : i = 0
  · simp [hi,a,embed]
  simp [hi]

variable {Q : FieldLaw 2} {Δ : ℝ}

theorem mirror_law (s : Radial.System Q Δ)
    (ho : Interaction.OrthogonalLaw (normalizedLaw Q)) :
    MeasurePreserving mirrorField (normalizedLaw Q).toMeasure (normalizedLaw Q).toMeasure :=
  (transform_ae s.normalized ho reflect).comp (Annulus.move_preserving s.normalized _)

theorem mirror_preserving {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {m : ℕ} (v : Model Q Δ m A) :
    MeasurePreserving mirrorField (normalizedLaw Q).toMeasure (normalizedLaw Q).toMeasure :=
  mirror_law v.system v.orthogonal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end

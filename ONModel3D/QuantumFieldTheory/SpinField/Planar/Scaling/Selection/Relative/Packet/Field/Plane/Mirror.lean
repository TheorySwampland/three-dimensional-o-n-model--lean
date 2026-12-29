module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Mirror.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Magnetic.Definition

/-! Reflection carries the field record to the reflected region and
implements the affine symmetry of lifted regular letter tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane

open Critical MeasureTheory Reference Meet.Reading
open Equator.Rigid (normalizedLaw)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A)

open Stress.Fixed.Construction.Mesh.Root (embed)
open LocalTest (regular)

open QFTInfra.Foundation (Point)
open Recovery.Strong.Magnetic (info)

theorem mirror_info {U V : Set (Point 2)}
    (h : ∀ x ∈ U, Collision.Mirror.point (1/2) x ∈ V) :
    @Measurable (Field 2) (Field 2) (info V) (info U) mirrorField := by
  unfold info
  apply measurable_comap_iff.mpr
  let _ : MeasurableSpace (Field 2) := info V
  apply Measurable.of_eval
  intro f
  let T := Collision.Mirror.point (1/2) '' tsupport ⇑f.val
  have hc : Continuous (Collision.Mirror.point (1/2)) :=
    (ConstructiveQFT.Model.Ising3D.ScalingLimit.coordinateFieldMirror 0).reflect.continuous.comp
      (continuous_id.sub continuous_const)
  have hk : IsCompact T := f.property.1.image hc
  have hs : Function.support ⇑(mirrorTest f.val) ⊆ T := by
    intro x hx
    rw [Function.mem_support,mirror_test_apply] at hx
    exact ⟨_,subset_tsupport _ hx,Collision.Mirror.point_involutive _ x⟩
  refine Recovery.Strong.Magnetic.evaluate
    (HasCompactSupport.of_support_subset_isCompact hk hs)
    ((closure_minimal hs hk.isClosed).trans ?_)
  rintro _ ⟨x,hx,rfl⟩
  exact h x (f.property.2 hx)

theorem lift_theta (x : regular v.fixed) :
    lift v (theta v x).val =ᵐ[(normalizedLaw Q).toMeasure] (lift v x.val) ∘ mirrorField := by
  refine (lift_shift v (site 1 0) (v.U.onTest v.fixed reflect x)).trans ?_
  exact (Annulus.move_preserving v.system.normalized (embed (site 1 0))).quasiMeasurePreserving.ae_eq_comp
    (lift_onTest v reflect x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end

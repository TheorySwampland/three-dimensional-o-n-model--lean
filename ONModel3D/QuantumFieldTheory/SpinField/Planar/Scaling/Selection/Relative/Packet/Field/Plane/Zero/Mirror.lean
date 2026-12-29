module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Zero.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Mirror
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Line
import Mathlib.Tactic.Linarith

/-! The geometric reflection through the origin acts by pullback
on both magnetic components. It preserves the normalized field
law and interchanges the two open half-space records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane

open Critical Filter MeasureTheory
open Equator.Rigid (normalizedLaw)
open NonGaussian (betaChi)
open Recovery.Strong.Magnetic (info info_le)
open Recovery.Separation.Boundary (Markov ProjectionLimit)
open QFTInfra.Foundation (Point)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

open Annulus (move move_preserving move_info move_add move_zero)

open Stress.Fixed.Construction.Mesh.Root (embed)
open Meet.Restart.Tagged.Omit (transform)
open Uniqueness.Rank.Radial.Wall.Read (gain)

def zeroMirror := transform reflect

private theorem undo_shift (ω : Field 2) :
    zeroMirror ω = mirrorField (move (-embed (site 1 0)) ω) := by
  rw [mirrorField,Function.comp_apply,move_add,add_neg_cancel,move_zero]
  rfl

private theorem point_zero (x : Point 2) :
    Collision.Mirror.point (1/2) (x - -embed (site 1 0)) = Collision.Mirror.point 0 x := by
  funext i
  rw [Collision.Mirror.point_apply,Collision.Mirror.point_apply]
  cases i using Fin.cases <;> simp [embed]

theorem zeroMirror_apply (ω : Field 2) (f : SpinTest 2) :
    zeroMirror ω f = ω (SchwartzMap.compSubConstCLM ℝ (-embed (site 1 0)) (mirrorTest f)) := by
  rw [undo_shift,mirror_apply]
  rfl

theorem zeroMirror_component (ω : Field 2) (i : Fin 2) (f : RealTest) :
    zeroMirror ω (componentTest i f) = ω (componentTest i (Collision.Mirror.reflect 0 f)) := by
  rw [zeroMirror_apply]
  apply congrArg ω
  apply SchwartzMap.ext
  intro x
  rw [SchwartzMap.compSubConstCLM_apply,mirror_test_apply,point_zero]
  rfl

theorem zeroMirror_twice (ω : Field 2) : zeroMirror (zeroMirror ω) = ω := by
  apply ContinuousLinearMap.ext
  intro f
  rw [zeroMirror_apply,zeroMirror_apply]
  apply congrArg ω
  apply SchwartzMap.ext
  intro x
  simp only [SchwartzMap.compSubConstCLM_apply,mirror_test_apply,point_zero,
    Collision.Mirror.point_involutive _ x]

theorem zeroMirror_law (s : Radial.System Q Δ)
    (ho : Interaction.OrthogonalLaw (normalizedLaw Q)) :
    MeasurePreserving zeroMirror (normalizedLaw Q).toMeasure (normalizedLaw Q).toMeasure :=
  transform_ae s.normalized ho reflect

theorem zeroMirror_preserving (s : Radial.System Q Δ) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hQ : Q ∈ clusterLaws ν S p) :
    MeasurePreserving zeroMirror (normalizedLaw Q).toMeasure (normalizedLaw Q).toMeasure :=
  zeroMirror_law s (Thermal.Infrared.Wedge.Kernel.scaled_orthogonal
    (Equator.Rigid.cluster_orthogonal hν hS hQ) (gain Q))

theorem zeroMirror_info {U V : Set (Point 2)}
    (h : ∀ x ∈ U, Collision.Mirror.point 0 x ∈ V) :
    @Measurable (Field 2) (Field 2) (info V) (info U) zeroMirror := by
  unfold info
  apply measurable_comap_iff.mpr
  let _ : MeasurableSpace (Field 2) := info V
  apply Measurable.of_eval
  intro f
  change Measurable (fun ω : Field 2 => zeroMirror ω f.val)
  simp only [zeroMirror_apply]
  let T := Collision.Mirror.point 0 '' tsupport ⇑f.val
  have hc : Continuous (Collision.Mirror.point 0) :=
    (ConstructiveQFT.Model.Ising3D.ScalingLimit.coordinateFieldMirror 0).reflect.continuous.comp
      (continuous_id.sub continuous_const)
  have hk : IsCompact T := f.property.1.image hc
  have hs : Function.support ⇑(SchwartzMap.compSubConstCLM ℝ (-embed (site 1 0)) (mirrorTest f.val)) ⊆ T := by
    intro x hx
    rw [Function.mem_support,SchwartzMap.compSubConstCLM_apply,mirror_test_apply,point_zero] at hx
    exact ⟨_,subset_tsupport _ hx,Collision.Mirror.point_involutive _ x⟩
  refine Recovery.Strong.Magnetic.evaluate
    (HasCompactSupport.of_support_subset_isCompact hk hs)
    ((closure_minimal hs hk.isClosed).trans ?_)
  rintro _ ⟨x,hx,rfl⟩
  exact h x (f.property.2 hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end

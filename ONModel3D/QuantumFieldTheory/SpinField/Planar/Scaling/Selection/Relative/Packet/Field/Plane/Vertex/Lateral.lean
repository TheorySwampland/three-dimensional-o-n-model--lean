module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Middle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Translation.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Height

/-! Tangential shifts preserve every strip in the middle-plane record.
On the lattice the same shifts commute with the reflected remainder,
without an invariance condition on the original observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open Critical Reference Meet.Reading
open Equator.Rigid (normalizedLaw)
open QFTInfra.Foundation (Point)
open Annulus (move move_preserving move_info move_add move_zero)
open Annulus.Symmetry.Physical.Translation (shift)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Meet.Restart.Layer (shiftMap shiftMap_add)
open LocalTest (regular)

variable {Q : FieldLaw 2} {Δ : ℝ}

private theorem move_middle {x : Point 2} (hx : x 0 = 0) :
    @Measurable (Field 2) (Field 2) middle middle (move x) := by
  intro U hU
  unfold middle Projection.record at *
  refine MeasurableSpace.measurableSet_iInf.mpr fun n => ?_
  have h := MeasurableSpace.measurableSet_iInf.mp hU n
  refine move_info (U := Projection.strip normal (1/2) (thickness n))
    (V := Projection.strip normal (1/2) (thickness n)) x ?_ h
  intro y hy
  simpa only [Projection.strip,Set.mem_inter_iff,Projection.upper,Projection.lower,
    Set.mem_ofPred_eq,normal,Pi.sub_apply,hx,sub_zero] using hy

theorem forecast_shift (s : Radial.System Q Δ) (y : Tangent) (F : Radial.Ambient Q) :
    forecast Q (shift s (embed (site 0 y)) F) =
      shift s (embed (site 0 y)) (forecast Q F) := by
  have he : embed (site 0 y) 0 = 0 := by
    change ((site 0 y 0 : ℤ) : ℝ) = 0
    simp
  exact Projection.commute middle_le middle_le
    (move_preserving s.normalized (embed (site 0 y)))
    (move_preserving s.normalized (-embed (site 0 y)))
    (fun ω => by rw [move_add,neg_add_cancel,move_zero])
    (move_middle he) (move_middle (by rw [Pi.neg_apply,he,neg_zero])) F

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {m : ℕ} (v : Model Q Δ m A)

private theorem loss_move (F : regular v.fixed) (L : ℕ) (y : Tangent) :
    loss v F L y = atSite v (loss v F L 0) 0 y := by
  have he (x : regular v.fixed) (j : ℤ) :
      shiftMap v.fixed v.homogeneous (site 0 y) (atSite v x j 0) = atSite v x j y := by
    rw [atSite,← LinearMap.comp_apply,← shiftMap_add,← site_add,zero_add,add_zero]
    rfl
  change loss v F L y = shiftMap v.fixed v.homogeneous (site 0 y) (loss v F L 0)
  simp only [loss,forward,retained,map_sub,map_sum,map_smul,he]

theorem lateral_opposite (F : regular v.fixed) (L : ℕ) (y : Tangent) :
    opposite v F L y = atSite v (opposite v F L 0) 0 y := by
  rw [opposite,loss_move v F L y,atSite,theta,LinearMap.comp_apply,v.U.onTest_shift,
    v.sites,reflect_site,neg_zero,← LinearMap.comp_apply,← shiftMap_add,add_comm,
    shiftMap_add,LinearMap.comp_apply]
  rfl

theorem lateral_error (F : regular v.fixed) (L : ℕ) (y : Tangent) :
    error v F L y = atSite v (error v F L 0) 0 y := by
  rw [error,loss_move v F L y,lateral_opposite v F L y]
  exact (map_add (shiftMap v.fixed v.homogeneous (site 0 y)) _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end

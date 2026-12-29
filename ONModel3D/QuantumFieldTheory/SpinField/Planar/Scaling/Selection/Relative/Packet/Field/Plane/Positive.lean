module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Iteration.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Average.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Positive.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Early
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Piece
import Mathlib.Tactic.Linarith

/-! Opposite private supports for translated spatial increments.
The strict sensor radius leaves the half-integer separating plane
free even at the two nearest permitted lattice levels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane

open Critical Filter MeasureTheory Reference Meet.Reading
open Equator.Rigid (normalizedLaw)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A)

open Stress.Fixed.Construction.Mesh.Root (embed)
open LocalTest (regular)

open QFTInfra.Foundation (Point)
open Recovery.Strong.Magnetic (info)
open Meet.Restart.Layer (shiftMap)

private theorem observed_piece (x : regular v.fixed) (n : ℕ) (i : Site) (U : Set (Point 2))
    (hs : ∀ (j : Site), j ∈ box n → ∀ z : Point 2, ‖z - embed i - embed j‖ ≤ v.a → z ∈ U) :
    AEStronglyMeasurable[info U]
      (lift v (shiftMap v.fixed v.homogeneous i (piece x n)).val)
      (normalizedLaw Q).toMeasure := by
  obtain ⟨f,hf⟩ := v.representative (piece x n) (piece_local x n)
  let V := ⋃ j ∈ box n, Metric.closedBall (embed j) v.a
  have hm : Measurable[info V] (mean v.W n f) :=
    measurable_mean v.actual.inside (fun j hj z hz =>
      Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hj,hz⟩⟩) f
  have ht := Annulus.move_info (U := V) (V := U) (embed i) (by
    intro z hz
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hz
    obtain ⟨h,hz⟩ := Set.mem_iUnion.mp hj
    rw [Metric.mem_closedBall,dist_eq_norm] at hz
    exact hs j h z hz)
  refine (hm.comp ht).aestronglyMeasurable.congr ?_
  refine Filter.EventuallyEq.symm ((lift_shift v i (piece x n)).trans ?_)
  rw [hf]
  exact (Annulus.move_preserving v.system.normalized (embed i)).quasiMeasurePreserving.ae_eq_comp
    (lift_expand v n f)

private theorem axis (n : ℕ) (j : ℤ) (y : Tangent) {u : Site} (hu : u ∈ box n)
    {z : Point 2} (hz : ‖z - embed (site j y) - embed u‖ ≤ v.a) :
    -(n:ℝ) - 1/2 < z 0 - j ∧ z 0 - j < n + 1/2 := by
  have hb := (norm_le_pi_norm u 0).trans (Critical.mem_box_norm.mp hu)
  have ht := (norm_le_pi_norm _ 0).trans hz
  rw [Int.norm_eq_abs,abs_le] at hb
  change ‖z 0 - (j:ℝ) - (u 0:ℝ)‖ ≤ v.a at ht
  rw [Real.norm_eq_abs,abs_le] at ht
  constructor <;> linarith only [hb.1,hb.2,ht.1,ht.2,v.actual.narrow]

theorem positive_piece (x : regular v.fixed) (n : ℕ) (j : ℤ) (y : Tangent) (hn : (n:ℤ) < j) :
    AEStronglyMeasurable[info above]
      (lift v (shiftMap v.fixed v.homogeneous (site j y) (piece x n)).val)
      (normalizedLaw Q).toMeasure := by
  refine observed_piece v x n _ _ fun u hu z hz => ?_
  have he : (n:ℝ)+1 ≤ j := by exact_mod_cast Int.add_one_le_iff.mpr hn
  change 1/2 < z 0
  linarith only [(axis v n j y hu hz).1,he]

theorem negative_piece (x : regular v.fixed) (n : ℕ) (j : ℤ) (y : Tangent) (hn : j ≤ -(n:ℤ)) :
    AEStronglyMeasurable[info belowPlane]
      (lift v (shiftMap v.fixed v.homogeneous (site j y) (piece x n)).val)
      (normalizedLaw Q).toMeasure := by
  refine observed_piece v x n _ _ fun u hu z hz => ?_
  have he : (j:ℝ) ≤ -(n:ℝ) := by exact_mod_cast hn
  change z 0 < 1/2
  linarith only [(axis v n j y hu hz).2,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end

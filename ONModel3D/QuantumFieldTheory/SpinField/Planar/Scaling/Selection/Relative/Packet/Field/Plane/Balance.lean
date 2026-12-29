module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Line

/-! The finite reflected identity in the normalized field.
Only the part of the positive slab with letter support strictly
above the midplane is reflected through its common record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane

open Critical Reference Meet.Reading Filter
open Uniqueness.Rank.Radial.Wall.Read (space)
open Recovery.Letter.Restart.Symmetry (Group3)
open Annulus.Symmetry (halfTurn)
open LocalTest (regular)
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ} (v : Model Q Δ m A)

open Equator.Rigid (normalizedLaw)
open MeasureTheory NonGaussian
open Recovery.Strong.Magnetic (info)

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

theorem retained_read (x : regular v.fixed) (L M : ℕ) :
    AEStronglyMeasurable[info above] (lift v (row M (retained v x L)).val)
      (normalizedLaw Q).toMeasure := by
  let U := lpMeas ℝ ℝ (info above) 2 (normalizedLaw Q).toMeasure
  rw [← mem_lpMeas_iff_aestronglyMeasurable (𝕜 := ℝ)]
  simp only [row,retained,Submodule.coe_sum,Submodule.coe_smul_of_tower,map_smul,map_sum]
  refine U.smul_mem _ (U.sum_mem fun y _ => U.sum_mem fun j hj =>
    U.smul_mem _ (U.sum_mem fun n hn => ?_))
  rw [Finset.mem_range] at hn
  have hj' := (positive_mem.mp hj).2
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr (positive_piece v x n j y (by omega))

theorem row_read {Y : Tangent → Radial.Ambient Q}
    (hY : ∀ y, AEStronglyMeasurable[info above] (Y y) (normalizedLaw Q).toMeasure)
    (M : ℕ) :
    AEStronglyMeasurable[info above] ⇑(row M Y) (normalizedLaw Q).toMeasure := by
  let U := lpMeas ℝ ℝ (info above) 2 (normalizedLaw Q).toMeasure
  rw [← mem_lpMeas_iff_aestronglyMeasurable (𝕜 := ℝ),row]
  exact U.smul_mem _ (U.sum_mem fun y _ => mem_lpMeas_iff_aestronglyMeasurable.mpr (hY y))

theorem balance (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    {x : regular v.fixed} (hx : x ∈ v.U.Sym v.fixed)
    {Y : Tangent → Radial.Ambient Q}
    (hY : ∀ y, AEStronglyMeasurable[info above] (Y y) (normalizedLaw Q).toMeasure)
    (L M : ℕ) :
    ⟪forecast Q (lift v (bulk v x L M).val),row M Y⟫ -
      ⟪forecast Q (lift v (row M (error v x L)).val),row M Y⟫ =
    2 * (⟪lift v (row M (backward v x L)).val,row M Y⟫ -
      ⟪lift v (row M (opposite v x L)).val,row M Y⟫) := by
  have h := forecast_pair v hν hS hp hQ (retained_read v x L M) (row_read hY M)
  rw [restored v L hx,theta_retained v L hx] at h
  simpa only [Submodule.coe_sub,map_sub,inner_sub_left] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end

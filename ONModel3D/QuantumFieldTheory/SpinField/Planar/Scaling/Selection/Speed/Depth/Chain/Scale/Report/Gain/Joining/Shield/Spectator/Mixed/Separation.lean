module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Mixed.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Packing.Nearest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Mesh
import Mathlib.Tactic.Linarith

/-! The nearest-neighbor cutoff survives rounding. A site whose wall is large enough to resample is separated even from neighbors with zero integer radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Mixed

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric StatisticalMechanics
open Equator.Rigid (axialUnit axialUnit_exact normalizedKernel normalizedLaw Measured Growth)
open Thermal.Dose (arm)
open Stress.Fixed.Construction.Visible.Endpoint (face face_bound face_depends face_continuous
  hole hole_subset)
open Stress (position)
open Stress.Fixed (Observable IsBoundedObservable integral_gibbsAverage_mul coordinate_bounded)
open Stress.Fixed.Construction.ContactGrid (spinWord spinWord_bounded)
open NonGaussian.Threshold (axial axial_pos)
open scoped Topology Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : Collision.State} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {ρ R Δ : ℝ} {n : ℕ}
    {O : Set (Point 2)} {Y : Field 2 → ℝ} {a b : Spacing} {u : Site} {d : Fin 2}

open Stress.Fixed.Construction (dist_position_le)
open Letter.Period.Magnetic.Packing (distance nearest_le nearest_le_one nearest_link)
open Collision (cell rounded_dist)
variable {x : Config 2 n} {e : ℝ}

theorem nearest_pos (hx : Function.Injective x) (i : Fin n) : 0 < Letter.Period.Magnetic.Packing.distance x i := by
  unfold Letter.Period.Magnetic.Packing.distance
  rcases nearest_link (fun j l => dist (x j) (x l)) Finset.univ i with h|⟨j,_,hj,h⟩
  · rw [h]; exact one_pos
  rw [h]
  exact dist_pos.mpr (hx.ne hj.symm)

theorem nearest_step (i : Fin n) : Letter.Period.Magnetic.Packing.distance x i ≤ 1 := nearest_le_one ..

def radiusAt (a : Spacing) (e : ℝ) (x : Config 2 n) (i : Fin n) : ℕ :=
  cut a (e * Letter.Period.Magnetic.Packing.distance x i)

theorem radiusAt_le (a : Spacing) (he : 0 < e) (hx : Function.Injective x) (i : Fin n) :
    a.val * radiusAt a e x i ≤ e * Letter.Period.Magnetic.Packing.distance x i :=
  cut_le a (mul_pos he (nearest_pos hx i)).le

theorem within (a : Spacing) (he : 0 < e) (hx : Function.Injective x) (i : Fin n)
    {z : Site} (hz : z ∈ StatisticalMechanics.move (Collision.cell a (x i)) (box (radiusAt a e x i))) :
    dist (position a z) (position a (Collision.cell a (x i))) ≤ e * Letter.Period.Magnetic.Packing.distance x i := by
  have hh : z - Collision.cell a (x i) ∈ box (radiusAt a e x i) := by
    simpa using (StatisticalMechanics.mem_move (Λ := box (radiusAt a e x i)) (Collision.cell a (x i)) (z - Collision.cell a (x i))).mp
      (by simpa using hz)
  refine (dist_position_le _ _ _).trans (le_trans ?_ (radiusAt_le a he hx i))
  rw [dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (mem_box_norm.mp hh) a.property.le

theorem distant (a : Spacing) (he : 0 < e) (he' : e ≤ 1/16)
    (hx : Function.Injective x) (i j : Fin n) (hij : i ≠ j) (hr : 5 ≤ radiusAt a e x i) :
    Disjoint (StatisticalMechanics.move (Collision.cell a (x i)) (box (radiusAt a e x i)))
      (StatisticalMechanics.move (Collision.cell a (x j)) (box (radiusAt a e x j))) := by
  refine Finset.disjoint_left.mpr fun z hi hj => ?_
  have hi' : Letter.Period.Magnetic.Packing.distance x i ≤ dist (x i) (x j) :=
    nearest_le _ _ _ (Finset.mem_univ j) hij.symm
  have hj' : Letter.Period.Magnetic.Packing.distance x j ≤ dist (x i) (x j) := by
    rw [dist_comm]
    exact nearest_le _ _ _ (Finset.mem_univ i) hij
  have h₁ := mul_le_mul he' hi' (nearest_pos hx i).le (by norm_num : (0:ℝ) ≤ 1/16)
  have h₂ := mul_le_mul he' hj' (nearest_pos hx j).le (by norm_num : (0:ℝ) ≤ 1/16)
  have hz (k) (h : z ∈ StatisticalMechanics.move (Collision.cell a (x k)) (box (radiusAt a e x k))) :
      dist (position a z) (x k) ≤ e * Letter.Period.Magnetic.Packing.distance x k + a.val :=
    (dist_triangle _ _ _).trans (add_le_add (within a he hx k h) (rounded_dist a _))
  have ha := (le_mul_of_one_le_right a.property.le
    (show (1:ℝ) ≤ radiusAt a e x i by exact_mod_cast (show 1 ≤ radiusAt a e x i by omega))).trans
      (radiusAt_le a he hx i)
  have hd := dist_triangle (x i) (position a z) (x j)
  rw [dist_comm (x i) (position a z)] at hd
  linarith only [ha,hd,hz i hi,hz j hj,h₁,h₂,dist_pos.mpr (hx.ne hij)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Mixed
end

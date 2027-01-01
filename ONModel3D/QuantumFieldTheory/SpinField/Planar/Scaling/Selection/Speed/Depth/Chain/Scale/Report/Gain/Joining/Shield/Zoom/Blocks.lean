module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Leg
import Mathlib.Tactic.Linarith

/-! Put every resampling box inside its prescribed open wall. No loss
of separation occurs from rounding the centers or the individual radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric StatisticalMechanics
open Equator.Rigid (axialUnit axialUnit_exact normalizedKernel Measured)
open Thermal.Dose (arm)
open Stress.Fixed.Construction.Visible.Endpoint (face face_bound face_depends face_continuous)
open Stress (position)
open Network.Mobius.Table (Mesh dilate_unit)
open Critical.Interaction (UnitTwoPoint)
open scoped Topology Classical
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {ρ R Δ : ℝ} {v : Point 2} {n : ℕ}
    {O : Set (Point 2)} {Y : Field 2 → ℝ}

open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Fixed.Construction.Visible.Endpoint (hole hole_subset)
open Network.Mobius.Table (position_sub)
variable {a : ℕ → Spacing} {r : Fin n → Spacing} {x : Fin n → Point 2}
    {o : ℕ → Fin n → Site} {U : Ultrafilter ℕ}

def cellRadius (r b : Spacing) := meshRadius (lens r b)

theorem cells_fit (ha : Vanishing a) (r : Fin n → Spacing)
    (hx : ∀ j, Tendsto (fun k => position (a k) (o k j)) atTop (𝓝 (x j))) :
    ∀ᶠ k in atTop, ∀ j z, z ∈ move (o k j) (box (cellRadius (r j) (a k))) →
      dist (position (a k) z) (x j) < 2 * (r j).val := by
  refine eventually_all.mpr fun j => ?_
  have hh := ((lens_limit ha (r j)).add ((hx j).dist (tendsto_const_nhds (x := x j))))
  rw [dist_self,add_zero] at hh
  filter_upwards [hh.eventually_lt_const
    (show (r j).val < 2 * (r j).val by linarith only [show 0 < (r j).val from (r j).property])] with k hk z hz
  refine (dist_triangle _ (position (a k) (o k j)) _).trans_lt
    ((add_le_add ?_ le_rfl).trans_lt hk)
  rw [dist_eq_norm,← position_sub,show ∀ w, ‖position (a k) w‖ = (a k).val * ‖w‖
    from norm_sample_site _]
  obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hz
  change (a k).val * ‖o k j + u - o k j‖ ≤ _
  rw [add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_left (mem_box_norm.mp hu) (a k).property.le

theorem cells_away (ha : Vanishing a)
    (hx : ∀ j, Tendsto (fun k => position (a k) (o k j)) atTop (𝓝 (x j)))
    (hd : Pairwise fun i j => 2 * ((r i).val + (r j).val) ≤ dist (x i) (x j))
    (he : ∀ i y, y ∈ O → 2 * (r i).val ≤ dist y (x i)) :
    ∀ᶠ k in atTop,
      (Pairwise fun i j => Disjoint (move (o k i) (box (cellRadius (r i) (a k))))
        (move (o k j) (box (cellRadius (r j) (a k))))) ∧
      ∀ i y, y ∈ hole (cellRadius (r i) (a k)) (o k i) → position (a k) y ∉ O := by
  filter_upwards [cells_fit ha r hx] with k hk
  constructor
  · intro i j hij
    refine Finset.disjoint_left.mpr fun y hi hj => ?_
    have h := hk i y hi
    rw [dist_comm] at h
    exact (hd hij).not_gt ((dist_triangle _ _ _).trans_lt
      ((add_lt_add h (hk j y hj)).trans_eq (mul_add ..).symm))
  exact fun i y hy h => (he i _ h).not_gt (hk i y (hole_subset _ _ hy))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end

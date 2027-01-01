module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Observable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Legal

/-! A countable list of measurable pole candidates. For every protected graph the candidate indexed by a largest item works. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Network Network.Flow
open Atlas (Space)
open QFTInfra.Foundation (Point radius)
open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

variable {z w : Space} {r s d : ℝ}

namespace Graph

variable {g : Graph} {B D : ℝ}

variable {A : ℝ}


def displaced (z : Space) (r : ℝ) := Atlas.chart z (fun i => if i = 0 then r else 0)

theorem displaced_bound (hz : ‖z‖ = 1) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    r/2 ≤ dist z (displaced z r) ∧ dist z (displaced z r) ≤ r := by
  let x : Point 2 := fun i => if i = 0 then r else 0
  have he : radius x = r := by
    rw [← sq_eq_sq₀ (show 0 ≤ radius x from Real.sqrt_nonneg _) hr,Atlas.radius_sq]
    norm_num [x]
  change r/2 ≤ dist z (Atlas.chart z x) ∧ dist z (Atlas.chart z x) ≤ r
  constructor
  · rw [dist_comm,← sq_le_sq₀ (by positivity) dist_nonneg,Atlas.chart_distance hz,he]
    have hu := Atlas.unit_lower (K := 1) x (by linarith only [he,hr'])
    nlinarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg r),sq_nonneg r]
  have h := Atlas.chart_short z x 0
  rw [Atlas.chart_zero hz,sub_zero,he] at h
  exact (dist_comm ..).trans_le h

def candidate (D B : ℝ) (m : ℕ) (g : Graph) : Space :=
  if h : m < g.word.1 then
    -displaced (g.point ⟨m,h⟩) (D * g.finalScale B ⟨m,h⟩) else Atlas.north

theorem candidate_norm (D B : ℝ) (m : ℕ) (g : Graph) : ‖candidate D B m g‖ = 1 := by
  unfold candidate
  split
  · exact (norm_neg _).trans (Atlas.chart_norm ..)
  exact Atlas.north_norm

set_option maxHeartbeats 1000000 in
theorem measurable_candidate (D B : ℝ) (m : ℕ) : Measurable (candidate D B m) := by
  refine measurable fun n => ?_
  by_cases hm : m < n
  · let i : Fin n := ⟨m,hm⟩
    have he := (measurable_final B i).const_mul D
    have hx : Measurable (fun x : Input n => fun j : Fin 3 =>
        if j = 0 then D * (assemble n x).finalScale B i else 0) :=
      measurable_pi_iff.mpr fun _ => Measurable.ite (MeasurableSet.const _) he measurable_const
    have eq (x : Input n) : candidate D B m (assemble n x) =
        -displaced ((assemble n x).point i) (D * (assemble n x).finalScale B i) :=
      dite_eq_left hm
    simp only [Function.comp_def,eq]
    simpa only [displaced,Function.comp_def] using!
      (Atlas.measurable_chart.comp ((measurable_point i).prodMk hx)).neg
  have eq (x : Input n) : candidate D B m (assemble n x) = Atlas.north := dite_eq_right hm
  simp only [Function.comp_def,eq]
  exact measurable_const

end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end

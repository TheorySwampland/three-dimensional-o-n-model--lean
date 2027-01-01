module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Exterior.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Separate each child observation from a fixed exterior region in the true microscopic mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric StatisticalMechanics
open Stress (position)
open Stress.Fixed (Observable IsBoundedObservable prediction prediction_nonneg)
open Equator.Rigid (axialUnit)
open Collision (cell)
open Network.Mobius (Table)
open Network.Mobius.Table (Mesh place read_shift sample_bounded tracks_cell Priced Clean position_sub)
open Recovery.Strong.Exterior (Cylinder)
open Recovery.Strong.Magnetic (info)
open scoped Topology Classical
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {ρ R : ℝ} {v : Point 2} {n : ℕ}
    {O : Set (Point 2)} {Y : Field 2 → ℝ}

theorem misses (m : Mesh ν S p Q R) (hρ : 0 < ρ)
    (hh : ∀ x ∈ O, 2*ρ ≤ dist x v) :
    ∀ᶠ k in atTop, Disjoint (Recovery.location (m.spacing k) ⁻¹' O)
      (move (cell (m.spacing k) v) (box ((m.shift v ρ hρ.le).radius k - 1)) : Set Site) := by
  have ht : Tendsto (fun k => position (m.spacing k) (cell (m.spacing k) v)) atTop (𝓝 v) :=
    tracks_cell m.vanishing _ _ (Set.mem_univ v)
  let q := m.shift v ρ hρ.le
  have he := ((ht.dist (tendsto_const_nhds (x := v))).add q.scale)
  rw [dist_self,zero_add] at he
  filter_upwards [he.eventually_lt_const (show ρ < 2*ρ by linarith)] with k hk
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  have ha := hh (position (m.spacing k) x) hx
  have hb : dist (position (m.spacing k) x) (position (m.spacing k) (cell (m.spacing k) v)) ≤
      (m.spacing k).val * (q.radius k:ℝ) := by
    rw [dist_eq_norm,← position_sub,show ∀ z, ‖position (m.spacing k) z‖ =
      (m.spacing k).val * ‖z‖ from norm_sample_site _]
    have hs : x ∈ move (cell (m.spacing k) v) (box (q.radius k - 1)) := hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hs
    change (m.spacing k).val * ‖cell (m.spacing k) v + z - cell (m.spacing k) v‖ ≤ _
    rw [add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left ((mem_box_norm.mp hz).trans (Nat.cast_le.mpr (Nat.sub_le _ _)))
      (m.spacing k).property.le
  exact (not_lt.mpr ha) ((dist_triangle _ _ _).trans_lt
    ((add_le_add hb le_rfl).trans_lt ((add_comm _ _).trans_lt hk)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end

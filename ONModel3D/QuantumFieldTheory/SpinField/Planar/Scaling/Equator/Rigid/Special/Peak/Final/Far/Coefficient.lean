module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Visit.Physical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform bound for the shifted scalar correction at every physical width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Scene

open Critical NonGaussian Real Filter Set Stress.Fixed
open Peak Peak.Curvature
open Equator.Quiet.Profile.Insertion (Frame)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
variable (s : Scene hν hS hp)

set_option maxHeartbeats 900000 in
theorem coefficients {ε : ℝ} (he : 0 < ε) :
    ∃ C > (0:ℝ), ∃ η > (0:ℝ), ∃ N : ℝ, ∀ z, s.Valid z → N ≤ z.depth → z.ν ≤ η →
      ∀ r : Rates, ∀ t : ℝ, |t| ≤ s.depth z.L z.R z.j / 2 →
        |(s.frame r z.L z.R z.j).coefficient 1 t| ≤ C * s.size z * exp (ε*|t|) := by
  have hξ : s.sampleTest.β + s.sampleTest.β < s.R.ξ := s.initial.space
  have hβ : s.sampleTest.β < 1 := by
    linarith only [s.sampleTest.power,hξ,s.R.reading.table.unit]
  obtain ⟨C,hC,η,hη,_,ha⟩ := Frame.Visit.control (E := s.sampleTest) hν s.R.hk
    s.R.rotation s.R.planes s.R.params s.R.fast s.R.small s.R.gain
    (zero_lt_one.trans_le (s.R.cost 2)) (s.R.all 2) s.R.reading.table s.R.window
    hξ s.initial.family inter_subset_right Source.Reference.test_bump
  have hq := half_pos he
  refine ⟨C*(1+exp (ε/2)/(ε/2)),by positivity,?_⟩
  apply s.deep
  intro z hz ht hv
  have hh := Frame.Visit.window_count hν hβ hq hC hη ha hz ht hv
  rw [show 2*(ε/2) = ε by ring] at hh
  filter_upwards [hh] with i hi r t h
  exact hi ((s.window r (z i).L (z i).R (z i).j).v^2) t h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Scene
end

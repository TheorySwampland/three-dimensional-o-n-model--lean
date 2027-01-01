module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Unit.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Visit.Physical
import Mathlib.Tactic.Ring

/-! Extract a common primary observation on every sufficiently deep visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame cut)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Peak Peak.Curvature
open Rigid.Special.WallFilter (Polar Reading)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {r : Rates} {D d P : ℝ} {z : Sample}


def hole (r : Rates) (M : ℝ) := exp (-(2*r.b*M))

theorem hole_pos (r : Rates) (M : ℝ) : 0 < hole r M := exp_pos _

theorem hole_eq (s : Scene hν hS hp) (r : Rates) (z : Sample) :
    (s.frame r z.L z.R z.j).ρ = hole r (s.depth z.L z.R z.j) := by
  change (exp (-(r.b)*s.depth z.L z.R z.j))^2 = _
  rw [hole,sq,← exp_add]
  congr 1
  ring

theorem late_pair (s : Scene hν hS hp) (r : Rates)
    {D : ℝ} (H : Shell ν D s.initial.g) (hd : 0 < r.b)
    (hg : 16*(2*r.b) ≤ s.initial.g.c) (hP : 0 < P) :
    ∃ C > (0:ℝ), s.Deep fun z =>
      let M := s.depth z.L z.R z.j
      let F := s.frame r z.L z.R z.j
      (Unit.sensor F ((hole r M)^2)).PairWindow H M (s.size z) z.ν (hole r M) C P z.L := by
  obtain ⟨C,hC,ε,hε,N,hi⟩ := Frame.Visit.pair_window (E := s.sampleTest)
    hν s.R.hk s.R.rotation s.R.planes s.R.params s.R.fast s.R.small s.R.gain
    (zero_lt_one.trans_le (s.R.cost 2)) (s.R.all 2) s.R.reading.table s.R.window
    s.initial.space s.initial.family inter_subset_right H (mul_pos two_pos hd) hg hP
  refine ⟨C,hC,ε,hε,max N s.sampleTest.T,fun z hz hn hq => ?_⟩
  have he : Sample.Valid s.sampleTest z :=
    ⟨hz.1,hz.1.2,hz.2.1,((le_max_right ..).trans hn).trans (min_le_left ..),hz.2.2⟩
  exact (hi z he ((le_max_left ..).trans hn) hq).1

theorem late_primary (s : Scene hν hS hp) (r : Rates)
    {D : ℝ} (H : Shell ν D s.initial.g) (hd : 0 < r.b)
    (hg : 16*(2*r.b) ≤ s.initial.g.c) (hP : 0 < P) :
    ∃ C > (0:ℝ), s.Deep fun z =>
      let M := s.depth z.L z.R z.j
      Unit.Primary (s.frame r z.L z.R z.j) H M (s.size z) z.ν P (hole r M) C z.L := by
  obtain ⟨C,hC,η,hη,N,hi⟩ := late_pair s r H hd hg hP
  refine ⟨C,hC,?_⟩
  apply s.deep
  intro y hy ht hv
  obtain ⟨_,_,hw⟩ := Frame.Visit.windows (g := s.initial.g) hν s.R.hk s.R.params
    (zero_lt_one.trans s.R.fast).le s.R.reading.table s.R.window
  have hs := Frame.Visit.span s.initial.space hy ht (mul_pos two_pos hd) hg
  have hj : Tendsto (fun i => ((y i).j:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun i => (hy i).depth_le) ht
  filter_upwards [hj.eventually hw,hs,s.initial.family.eventually_sample inter_subset_right
    (E := s.sampleTest) rfl hy ht hv,ht.eventually_ge_atTop N,hv.eventually_le_const hη]
    with i h₀ h₁ h₂ h₃ h₄
  have hp := (h₀ h₁).1
  have hm := hi _ (Scene.valid (hy i)) h₃ h₄
  intro M
  refine ⟨hm,hole_pos ..,hC,h₂,hp.polar,hp.read,?_⟩
  rw [hole_eq,sq]
  exact mul_le_of_le_one_right (hole_pos ..).le
    (exp_le_one_iff.mpr (neg_nonpos.mpr h₁.positive))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

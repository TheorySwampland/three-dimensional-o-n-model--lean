module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Alignment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Sample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Obtain the entire moving-unit chain from the original scene, before the curvature or point is chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open Selection.Speed (spacing)
open QFTInfra.Foundation (Point radius)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {F G : Frame} {X Y : Observable} {u v t s a b c d L R : ℝ} {w : Window}
    {x y : Point 2} {z : Site} {f g ω ψ : Point 2 → ℝ}

open Selection.Observation.Estimate.Discrete (Raw tensor vector vector_sub)
open WallFilter (grad_sub)
open WallFilter.Lattice (pair_sub)
open Equator.Quiet.Profile.Insertion (Entries Edge)
variable {U V : Raw} {M K H : ℝ}

open Peak.Wall (terminal)
open Selection.Observation.Estimate.Discrete.Change.Coarse (trajectory)
open Stress.Fixed.Construction.Mesh
open WallFilter.Linear
open scoped Topology
variable {ν : Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

open Peak (Sample)
open Peak.Curvature (atStep scale)
variable {r : Rates} {j : ℕ} {q : Sample}

open Equator.Quiet.Profile.Insertion (Rate Pricing PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame.Visit (windows span)
variable {δ C₀ : ℝ}

set_option maxHeartbeats 1000000 in
theorem ground (s₀ : Scene hν hS hp) (hr : s₀.Room r δ C₀) :
    s₀.Deep fun z =>
      let M := s₀.depth z.L z.R z.j
      let F := s₀.frame r z.L z.R z.j
      let w := s₀.window r z.L z.R z.j
      Ground F M s₀.initial.g.c s₀.initial.g.cost (s₀.size z) z.ν w.v := by
  apply s₀.deep
  intro z hz ht hv
  let g := s₀.initial.g
  have hξ : s₀.sampleTest.β + s₀.sampleTest.β < s₀.R.ξ := s₀.initial.space
  obtain ⟨_,_,h₁⟩ := windows (g := g) hν s₀.R.hk s₀.R.params
    (zero_lt_one.trans s₀.R.fast).le s₀.R.reading.table s₀.R.window
  have h₂ := span hξ hz ht hr.exponent.1 hr.width
  have hj : Tendsto (fun i => ((z i).j:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => (hz _).depth_le) ht
  have he := Source.primitive_error hz ht hv (div_pos g.rate (by norm_num : (0:ℝ) < 16))
  filter_upwards [hj.eventually h₁,h₂,Source.visit_primitive s₀.initial.family inter_subset_right
    hz ht hv,he.eventually_le_const one_pos] with i hi hs hd he'
  have hh := (hi hs).1
  let M := atStep s₀.sampleTest (z i)
  have hv' : (s₀.window r (z i).L (z i).R (z i).j).v = exp (-(r.b*M)) := by
    rw [← neg_mul]; rfl
  have h₀ : 0 ≤ g.c*M := by
    exact le_trans (mul_nonneg (by norm_num) hs.positive) hs.room
  have hroom : 16*(r.b*M) ≤ g.c*M := hs.room
  have hpos : 0 ≤ r.b*M := hs.positive
  refine ⟨hd,g.cost_pos.le,(hz i).size_pos,⟨(hz i).1.1.le,(hz i).2.1⟩,hh.time,h₀,?_,?_,?_,
    ?_,?_,le_rfl,hh.polar,?_⟩
  · change exp (-(g.c*M/16)) ≤ Sample.size s₀.sampleTest (z i)
    rw [show g.c*M/16 = g.c/16*M by ring]
    exact (div_le_one (hz i).size_pos).mp he'
  · rw [hv',exp_le_exp]
    change -(g.c*M/16) ≤ _
    linarith only [hroom]
  · rw [hv',le_div_iff₀ (by norm_num)]
    change exp (-(g.c/2*M))*64 ≤ _
    have hl : 64 ≤ exp (r.b*M) := hs.large
    exact (mul_le_mul_of_nonneg_left hl (exp_pos _).le).trans
      (by rw [← exp_add,exp_le_exp]; linarith only [hroom,hpos])
  · rw [hv']; exact hh.room
  · exact sq_pos_of_pos (exp_pos _)
  rw [hv']; exact hh.read

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end

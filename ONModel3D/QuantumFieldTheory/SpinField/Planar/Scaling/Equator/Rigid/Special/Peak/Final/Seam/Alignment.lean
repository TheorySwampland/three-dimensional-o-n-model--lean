module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Physical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! All sufficiently deep samples have a common exponential forecast for the two adjacent scalar readings. -/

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

set_option maxHeartbeats 900000 in
theorem alignment (s₀ : Scene hν hS hp) :
    ∃ C > (0:ℝ), ∀ r : Rates, s₀.Deep fun q =>
      Paired (rebase (s₀.frame r q.L q.R q.j) 1) (s₀.frame r q.L q.R (q.j+1))
        (s₀.initial.g.margin * s₀.depth q.L q.R q.j) C := by
  obtain ⟨E⟩ := Count.estimate hν
  obtain ⟨H,hH,he⟩ := Equator.Quiet.Profile.Insertion.edge
  have hi := s₀.initial.aligned.cost
  refine ⟨bondCost s₀ E H,lt_of_lt_of_le (by positivity) (le_max_left ..),?_⟩
  intro r
  apply s₀.deep
  intro z hz ht hv
  have hj : Tendsto (fun i => ((z i).j:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => (hz _).depth_le) ht
  have hd := (Peak.Curvature.tendsto_atStep hz ht).const_mul_atTop s₀.initial.g.margin_pos
  let c := 2*(s₀.initial.g.span/s₀.initial.g.c)
  filter_upwards [hj.eventually (stress_data s₀),hj.eventually_ge_atTop 1,
    hd.eventually_ge_atTop 4096,ht.eventually_ge_atTop (max s₀.initial.τ c)]
    with i hs h₁ h₂ h₃
  have hh : max s₀.initial.τ c ≤ (z i).depth := h₃
  have hc := (le_max_right ..).trans hh
  refine bond s₀ E he hH r (Scene.valid (s := s₀) (hz i))
    (((le_max_left ..).trans hh).trans (min_le_left ..))
    (hc.trans ((min_le_right ..).trans (min_le_left ..))) ?_ h₂
    (hs _ ⟨h₂,freedom_le s₀ h₁ _ _⟩)
  have hu : c ≤ (z i).R - ((z i).j+1:ℕ) :=
    hc.trans ((min_le_right ..).trans (min_le_right ..))
  push_cast at hu
  change c ≤ _
  linarith only [hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end

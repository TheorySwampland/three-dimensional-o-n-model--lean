module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Align successive scalar primitives in the unit of the second observation before any aperture is chosen. -/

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

variable (s₀ : Scene hν hS hp)

def freedom (L R t : ℝ) := s₀.initial.g.margin * scale s₀.initial.A.β L R t

def bondCost (E : Count.Estimate ν) (H : ℝ) :=
  price E H ((exp 1)^3*s₀.initial.J)

set_option maxHeartbeats 900000 in
theorem bond (E : Count.Estimate ν) (he : Edge H) (hh : 0 < H) (r : Rates)
    (hq : s₀.Valid q) (hL : s₀.initial.τ ≤ q.L)
    (hl : 2*(s₀.initial.g.span/s₀.initial.g.c) ≤ (q.j:ℝ)-q.L)
    (hr : 2*(s₀.initial.g.span/s₀.initial.g.c) ≤ q.R-(q.j:ℝ))
    (hd : 4096 ≤ freedom s₀ q.L q.R q.j)
    (hs : StressData s₀.R.V q.j (freedom s₀ q.L q.R q.j)) :
    Paired (rebase (s₀.frame r q.L q.R q.j) 1) (s₀.frame r q.L q.R (q.j+1))
      (freedom s₀ q.L q.R q.j) (bondCost s₀ E H) := by
  have ht : ((q.j+1:ℕ):ℝ) = (q.j:ℝ)+1 := by push_cast; rfl
  refine fit (F := rebase (s₀.frame r q.L q.R q.j) 1) (G := s₀.frame r q.L q.R (q.j+1)) E he hh hs rfl ht rfl (vector_scale 1 q.j (s₀.R.V q.j)).symm ?_ ?_
  · change vector (spacing ((q.j+1:ℕ):ℝ)) (s₀.R.V ((q.j+1:ℕ):ℝ)) = _
    rw [ht]
  intro u hu hx
  have hy := (inside_le q.j hd hu.1 hx).1
  have ha := s₀.initial.aligned.compare q.L q.R hL (fun y h => (hq.2.2 y h).2) q.j hl hr
    (q.j+1:ℝ) (by
      rw [add_sub_cancel_left,abs_one]
      exact le_trans (by norm_num : (1:ℝ) ≤ 4096/16) (div_le_div_of_nonneg_right hd (by norm_num)))
    _ hy
  have hp := control_sub (by linarith only [hd] : 0 ≤ freedom s₀ q.L q.R q.j) hy ha.1 ha.2
  rw [inner_eq _ hu.1] at hp
  simpa only [Scene.frame,rebase,ht,Count.inner] using hp

theorem freedom_le (ht : 1 ≤ t) (L R : ℝ) :
    freedom s₀ L R t ≤ t^s₀.R.ξ := by
  unfold freedom
  have h₀ := s₀.initial.g.margin_pos
  have hx := s₀.initial.g.small
  have h₁ : s₀.initial.g.margin ≤ 1 := by unfold Primitive.Control.margin; linarith only [hx]
  exact (mul_le_mul_of_nonneg_left (min_le_left ..) h₀.le).trans
    ((mul_le_of_le_one_left (rpow_nonneg (zero_le_one.trans ht) _) h₁).trans
      (rpow_le_rpow_of_exponent_le ht s₀.initial.space.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end

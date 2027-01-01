module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Prepare either endpoint using a single wall schedule and the observed amplitude bound. -/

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

variable {δ C₀ γ N M' m n a q₀ c k₀ C B : ℝ} {s₀ : Scene hν hS hp} {z : Sample}

def Ready (s₀ : Scene hν hS hp) (r : Rates) (E : Scheme ν) (z : Sample) :=
  let M := s₀.depth z.L z.R z.j
  let w := s₀.window r z.L z.R z.j
  let F := s₀.frame r z.L z.R z.j
  z.ν ≤ loss ∧ ∀ v ∈ Icc (0:ℝ) (4*r.b_x*M),
    Receiver (rebase F v) (resize w v) E (amplitude (s₀.size z) z.ν v) z.ν
      (s₀.initial.g.c/2*M) w.v v

theorem readiness (s₀ : Scene hν hS hp) :
    ∃ E : Scheme ν, ∀ {r : Rates} {δ C₀ : ℝ}, s₀.Room r δ C₀ → δ ≤ limit s₀ E →
      s₀.Late (Ready s₀ r E) := by
  obtain ⟨E,hE⟩ := moving s₀
  have hs : s₀.Late (fun z => z.ν ≤ loss) := ⟨0,loss,loss_pos,fun _ _ _ h => h⟩
  refine ⟨E,fun hr hd => hs.and (hE hr ?_)⟩
  have he : limit s₀ E ≤ 1/1024 := (min_le_left ..).trans (min_le_left ..)
  linarith only [hd,he]

theorem eligible {E : Scheme ν} (h : Order s₀ r E) (hz : s₀.Valid z) (hh : Ready s₀ r E z)
    (hm : 0 ≤ M) (ht : 100 ≤ r.b_x*M)
    (hd : s₀.depth z.L z.R z.j ∈ Icc (99/100*M) (101/100*M))
    (hv : v ∈ Icc (0:ℝ) (4*(r.b_x*M))) (hx : v ≤ 4*r.b_x*s₀.depth z.L z.R z.j)
    (he : Allow E (r.b_x*M)) (hc : Size (r.b_x*M) (s₀.R.K+2)) :
    Eligible (rebase (s₀.frame r z.L z.R z.j) v) (resize (s₀.window r z.L z.R z.j) v)
      E (r.b_x*M) (power E*(r.b_x*M)) (r.b_f*M) := by
  have hr := hh.2 v ⟨hv.1,hx⟩
  refine ⟨h.space hz hm ht hd hv,he,?_,⟨_,_,_,_,_,hr,?_,hv.2⟩⟩
  · linarith only [mul_le_mul_of_nonneg_right (power_gain E)
      (mul_nonneg h.center.le hm)]
  have hi := measured hz ((mul_nonneg (by norm_num) hm).trans hd.1)
  refine Size.of_nonneg hr.chain.size.le
    ((mul_le_mul_of_nonneg_right (hi.trans hc.le) (exp_pos _).le).trans ?_)
  rw [← exp_add,exp_le_exp]
  have hl := mul_le_mul_of_nonneg_right hh.1 hv.1
  unfold loss at hl
  linarith only [hl,hv.2,ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end

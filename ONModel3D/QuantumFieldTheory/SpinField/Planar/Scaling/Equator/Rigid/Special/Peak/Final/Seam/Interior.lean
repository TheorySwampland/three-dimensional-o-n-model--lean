module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Matched
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Alignment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Obtain uniform pointwise seam control on every sufficiently deep visit. -/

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

def Interior (s₀ : Scene hν hS hp) :=
  s₀.Uniform fun r _ => s₀.Late fun z =>
    Matched (s₀.frame r z.L z.R z.j) (s₀.frame r z.L z.R (z.j+1))
      (s₀.window r z.L z.R z.j) (s₀.window r z.L z.R (z.j+1))
      (r.b_x*s₀.depth z.L z.R z.j)

theorem interior (s₀ : Scene hν hS hp) : Interior s₀ := by
  obtain ⟨E,hE⟩ := readiness s₀
  obtain ⟨K,_,hK⟩ := alignment s₀
  have hl : limit s₀ E ≤ 1/1024 := (min_le_left ..).trans (min_le_left ..)
  refine ⟨limit s₀ E,⟨limit_pos ..,by linarith only [hl]⟩,1,le_rfl,fun r hr =>
    Eventually.of_forall fun _ => ?_⟩
  have hg := hE hr le_rfl
  have hh := order hr le_rfl
  have ht := (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id).const_mul_atTop hh.center
  have hu : ∀ᶠ M : ℝ in atTop, 100 ≤ M ∧ 100 ≤ r.b_x*M ∧
      Size (r.b_x*M) (s₀.R.K+2) ∧ Size (r.b_x*M) K ∧ ∃ k B C, Supply E (r.b_x*M) k B C :=
    (eventually_ge_atTop _).and ((ht.eventually_ge_atTop _).and
      ((ht.eventually (Size.eventually _)).and ((ht.eventually (Size.eventually _)).and
      (ht.eventually (supply E)))))
  refine ((eventual_depth s₀ hu).and (hg.and (hg.advance.and (late (hK r))))).mono ?_
  rintro z hz ⟨⟨hm,ht,hc,hk,k,B,C,hp⟩,hf,hg,hi⟩
  exact matched hh hz hf hg rfl hm ht hc hk hp hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Wide
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Deliver the price at every intermediate time before choosing the displaced observation. -/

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

open Peak.Curvature (tendsto_atStep)
variable {M : ℝ}

theorem late {s₀ : Scene hν hS hp} {P : Sample → Prop} (h : s₀.Deep P) :
    s₀.Late P := by
  obtain ⟨η,hη,N,he⟩ := h
  exact ⟨N,η,hη,he⟩

theorem moving (s₀ : Scene hν hS hp) :
    ∃ E : Scheme ν, ∀ {r : Rates} {δ C₀ : ℝ}, s₀.Room r δ C₀ → δ ≤ 1/64 → s₀.Late fun z =>
      let M := s₀.depth z.L z.R z.j
      let w := s₀.window r z.L z.R z.j
      let F := s₀.frame r z.L z.R z.j
      ∀ s ∈ Icc (0:ℝ) (4*r.b_x*M),
        Receiver (rebase F s) (resize w s) E (amplitude (s₀.size z) z.ν s) z.ν
          (s₀.initial.g.c/2*M) w.v s := by
  obtain ⟨E,hE⟩ := constants s₀
  refine ⟨E,?_⟩
  intro r δ C₀ hr hd
  refine (late (hE hr (hd.trans (by norm_num)))).mono ?_
  intro z _ h M w F s hs
  obtain ⟨hh,ha,hb,hc⟩ := interval hr hd h.2 hs (w := w) rfl
  exact h.1.receive hs.1 hh ha hb hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end

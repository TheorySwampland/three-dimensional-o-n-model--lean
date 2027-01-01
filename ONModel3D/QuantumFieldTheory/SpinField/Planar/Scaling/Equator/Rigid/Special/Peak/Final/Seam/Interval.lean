module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Constants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Keep room for both the transported aperture and its sampling cell throughout the long time interval. -/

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

variable {s₀ : Scene hν hS hp}

theorem ratios (hr : s₀.Room r δ C₀) (hd : δ ≤ 1/64) :
    4*r.b_x ≤ 1/2 ∧ 32*r.b_x ≤ s₀.initial.g.c ∧ r.b₂+4*r.b_x ≤ r.b ∧
      4*r.b_x ≤ r.b_f := by
  have hh := hr.outer.2.trans (mul_le_mul_of_nonneg_right hd hr.exponent.1.le)
  have hi := hr.inner.2.trans (mul_le_mul_of_nonneg_right hd hr.outer.1.le)
  have hf := hr.field.2.trans (mul_le_mul_of_nonneg_right hd hr.inner.1.le)
  have hs := hr.sensor.2.trans (mul_le_mul_of_nonneg_right hd hr.field.1.le)
  have hx := hr.annulus.2.trans (mul_le_mul_of_nonneg_right hd hr.sensor.1.le)
  refine ⟨?_,?_,?_,?_⟩ <;>
    linarith only [hr.exponent.1,hr.width,s₀.initial.g.small,hh,hi,hf,hs,hx,hr.annulus.1]

theorem interval (hr : s₀.Room r δ C₀) (hd : δ ≤ 1/64)
    (hm : 0 ≤ M) (hs : s ∈ Icc (0:ℝ) (4*r.b_x*M))
    (hw : w = Source.Lattice.Window.shrink r.b₂ r.b r.b₄ r.b_f r.C M) :
    s ≤ M/2 ∧ 8*s ≤ s₀.initial.g.c*M ∧ w.v ≤ exp (-s)*w.u ∧ 1 ≤ exp (-s)*w.f := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ratios hr hd
  subst w
  simp only [Source.Lattice.Window.shrink,← exp_add,exp_le_exp,one_le_exp_iff]
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [hs.2,mul_le_mul_of_nonneg_right h₁ hm]
  · linarith only [hs.2,mul_le_mul_of_nonneg_right h₂ hm]
  · linarith only [hs.2,mul_le_mul_of_nonneg_right h₃ hm]
  linarith only [hs.2,mul_le_mul_of_nonneg_right h₄ hm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end

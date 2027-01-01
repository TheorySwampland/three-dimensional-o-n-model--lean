module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Visit.Packet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose the common rate threshold and keep the scaled packet in the same calibrated trajectory. -/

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


open Source.Lattice (Window)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Equator.Quiet.Profile (Primitive)

variable {g : Primitive.Control} {M a q t B L C : ℝ}
    {F : Frame} {H : Shell F.ν D g}


variable {e : ℝ}

variable {μ δ C₀ : ℝ}

theorem setup (g : Primitive.Control) (hμ : 0 < μ) (he : 0 < e) :
    ∃ δ ∈ Ioc (0:ℝ) 1, ∃ C₀ ≥ (1:ℝ), ∀ r : Rates,
      Source.Room g δ C₀ r.b r.b₄ r.b₂ r.b_f r.b_h r.b_x r.C → Setup r g μ e := by
  let δ := min (g.c/64) (min (1/2) (e/4))
  have hp := g.rate
  have hi : 0 < δ := by unfold δ; positivity
  have ht : δ ≤ 1/2 := (min_le_right ..).trans (min_le_left ..)
  refine ⟨δ,⟨hi,by linarith only [ht]⟩,max 1 (max (1/μ) (1/e)),le_max_left ..,?_⟩
  intro r hr
  have hb := hr.exponent.1
  have he' := hr.exponent.2.trans (show δ ≤ e/4 from (min_le_right ..).trans (min_le_right ..))
  have hm := hr.exponent.2.trans (show δ ≤ g.c/64 from min_le_left ..)
  have h₁ := hr.outer.2.trans (mul_le_mul_of_nonneg_right ht hb.le)
  have h₂ := hr.inner.2.trans (mul_le_mul_of_nonneg_right ht hr.outer.1.le)
  have h₃ := hr.field.2.trans (mul_le_mul_of_nonneg_right ht hr.inner.1.le)
  refine ⟨hb,by linarith only [hm],hr.inner.1,hr.field.1,by linarith only [h₁,h₂,hb],
    by linarith only [h₃,hr.inner.1],by linarith only [h₃,h₂,hr.outer.1],
    by linarith only [h₁,hm,hb],by linarith only [he',h₁,hb],
    zero_lt_one.trans_le ((le_max_left ..).trans hr.factor),
    (div_le_iff₀' hμ).mp ((le_max_of_le_right (le_max_left ..)).trans hr.factor),
    (div_le_iff₀' he).mp ((le_max_of_le_right (le_max_right ..)).trans hr.factor)⟩

theorem scope (s : Scene hν hS hp) (hz : Sample.Valid s.sampleTest z)
    (ht : s.initial.τ ≤ z.L) (r : Rates) :
    reach (s.frame r z.L z.R z.j) s.initial.g z.L (s.depth z.L z.R z.j) := by
  refine ⟨_,_,_,s.initial.family.access,ht,?_⟩
  intro y hy
  have hm : s.depth z.L z.R z.j ≤ z.R - z.j :=
    (min_le_right ..).trans (min_le_right ..)
  exact (hz.2.2.2.2 y ⟨hy.1,hy.2.trans (show (z.j:ℝ) + s.depth z.L z.R z.j ≤ z.R
    by linarith only [hm])⟩).2

theorem smooth_size (h : Setup r g μ e) (w : Late r M B e)
    (he : F.ρ = hole r M) (hu : C ≤ exp (r.b*M/2)) :
    C * F.ρ ≤ middle r M B := by
  rw [he]
  refine (mul_le_mul_of_nonneg_right hu (hole_pos ..).le).trans ?_
  obtain ⟨h₁,h₂,h₃,_⟩ := Late.logs h w
  rw [middle,hole,← exp_add,exp_le_exp]
  linarith only [h₁,h₂,h₃,(abs_le.mp w.shift).1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

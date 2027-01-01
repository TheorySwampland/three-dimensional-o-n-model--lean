module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Mesh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Every sufficiently deep observation gives the same normalized scalar and
magnetic controls throughout the active strip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame PositiveSource)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Strong (Placement)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {z : Peak.Sample} {r : Rates} {m : ℕ}
    {F : Frame} {w : Window} {B C R A b σ v K M : ℝ} {f : Point 2 → ℝ}

open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Rate Pricing Edge cut cut_zero cut_mem cut_one)
open Equator.Quiet.Profile.Price (Paid)
open Equator.Quiet.Profile.Transport
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Source.Representation
open Source.Expansion (Schedule affine Series actual corrected)
open Source.Insertion (cov)
open Source.Lattice (siteAt)

variable {q t l a d u H L E J N : ℝ} {x : Point 2} {g ω : Point 2 → ℝ}
    {Y Z : Observable} {j : Site}

open Peak Peak.Curvature
variable {δ C₀ γ : ℝ} {G : Rig ν}

def frameReady (s : Scene hν hS hp) (r : Rates) (G : Rig ν) (z : Sample) :=
  let M := s.depth z.L z.R z.j
  let F := s.frame r z.L z.R z.j
  let w := s.window r z.L z.R z.j
  Ready F w G (s.size z) z.ν (s.initial.g.c*M)

theorem ready (s : Scene hν hS hp) :
    ∃ G : Rig ν, ∀ r : Rates, s.Room r (1/4) 1 → s.Late (frameReady s r G) := by
  obtain ⟨G,hG,hh⟩ := calibrate s
  refine ⟨G,fun r hr => ?_⟩
  have he := late (s.slice r hr.exponent.1 hr.width)
  have hq : s.Late (fun z => z.ν ≤ G.V.σ/2 ∧ z.ν ≤ 1/8) :=
    ⟨0,min (G.V.σ/2) (1/8),lt_min (half_pos G.V.exponent.1) (by norm_num),
      fun _ _ _ hv => le_min_iff.mp hv⟩
  refine ((he.and hh).and ((mesh s G hr le_rfl).and hq)).mono ?_
  rintro z _ ⟨⟨hc,hcal⟩,hm,hs,hp⟩
  let F := s.frame r z.L z.R z.j
  let w := s.window r z.L z.R z.j
  have h₁ : F.ρ*exp F.t ≤ w.v*exp F.t :=
    mul_le_mul_of_nonneg_right (hm.base.radius.trans hm.base.room) (exp_pos _).le
  have h₂ := hm.fine.trans h₁
  refine ⟨?_,hm.base,hm.point,hm.inner,hm.sensor,hm.outer,hs,hp,?_,hcal.1,
    (le_max_of_le_right (le_max_left ..)).trans h₂,
    (le_max_of_le_right (le_max_right ..)).trans h₂,hm.large⟩
  · rw [hG]
    exact hc
  rw [abs_div,abs_of_pos hc.size,div_le_iff₀ hc.size]
  exact hcal.2 r

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Ready
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The physical source, both apertures and the delay window are selected before
the curvature. A single late threshold therefore covers the whole strip. -/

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
variable {β : ℝ}

theorem room (hr : s.Room r (1/4) 1) :
    2*r.b_x ≤ r.b_f ∧ 2*r.b_x ≤ r.b₂ ∧ 3*r.b_x ≤ 2*r.b := by
  have hi := hr.outer.2
  have hh := hr.inner.2
  have hv := hr.field.2
  have ht := hr.sensor.2
  have he := hr.annulus.2
  constructor
  · linarith only [hv,ht,he,hr.annulus.1]
  constructor <;> linarith only [hi,hh,hv,ht,he,hr.annulus.1]

theorem range (hG : ∀ r : Rates, s.Room r (1/4) 1 → s.Late (frameReady s r G))
    (hr : s.Room r (1/4) 1) (hK : Tariff G K) (h₀ : C ≤ K) (h₁ : s.R.K+2 ≤ K)
    (hn : Degree G.V.σ N) (hγ : 2*γ*N ≤ r.b_x) (hγ' : 2*γ ≤ r.b_x)
    (hb : Floor ν β) (hR : 1 ≤ R)
    (hs : s.Late (fun z => Safe (s.frame r z.L z.R z.j) (s.window r z.L z.R z.j) R β C)) :
    s.Late (fun z =>
      let M := s.depth z.L z.R z.j
      Region (s.frame r z.L z.R z.j) (s.window r z.L z.R z.j) G (s.size z) z.ν
        (s.initial.g.c*M) (r.b_x*M) (2*(γ*M)) N K R) := by
  have hi := (show Tendsto (fun y : ℝ => y) atTop atTop from tendsto_id).const_mul_atTop
    hr.annulus.1
  have hh : ∀ᶠ M : ℝ in atTop, 0 ≤ M ∧ 10^9*K ≤ exp (r.b_x*M) :=
    (eventually_ge_atTop _).and ((tendsto_exp_atTop.comp hi).eventually_ge_atTop _)
  refine (((hG r hr).and hs).and (late (Variation.duration s hh))).mono ?_
  rintro z hz ⟨⟨hy,he⟩,hm,hu⟩ M
  obtain ⟨hj,hv,hx⟩ := room hr
  have hp : 0 ≤ M := hm
  refine ⟨hy,(Variation.amplitude hz hp).trans (by linarith only [h₁]),hK,hn,
    mul_nonneg hr.annulus.1.le hp,?_,?_,hu,?_,?_,?_,hR,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hγ' hp]
  · linarith only [mul_le_mul_of_nonneg_right hγ hp]
  · change exp _ ≤ exp (r.b_f*M)
    rw [exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hj hp]
  · change exp (-r.b₂*M) ≤ exp _
    rw [exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hv hp]
  · change exp (-r.b*M)^2 ≤ exp _
    rw [← exp_natCast_mul,exp_le_exp]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hx hp]
  intro R' hR' A hA hh v hv τ hτ hσ
  exact ⟨β,he.screen hb hR h₀ G hR' hA hh hv hτ hσ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central
end

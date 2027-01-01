module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Calibrate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reserve enough lattice sites for the sensor, the paired prediction and
the product estimate at all larger apertures. -/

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

def threshold (G : Rig ν) : ℝ :=
  max (max (G.V.P.size:ℝ) (G.nv:ℝ)) (max (G.ns:ℝ) (G.np:ℝ))

structure Mesh (F : Frame) (w : Window) (G : Rig F.ν) : Prop where
  large : 10^6 ≤ exp F.t
  fine : threshold G ≤ F.ρ*exp F.t
  sensor : 2*G.V.P.U*F.ρ ≤ w.v
  smooth : 0 < F.ρ
  inner : w.v ≤ w.u
  small : 8*w.v ≤ 1
  outer : 1 ≤ w.f

theorem mesh (s : Scene hν hS hp) (G : Rig ν) (hr : s.Room r δ C₀) (hd : δ ≤ 1/4) :
    s.Late fun z => Mesh (s.frame r z.L z.R z.j) (s.window r z.L z.R z.j) G := by
  have ht := (show Tendsto (fun y : ℝ => y) atTop atTop from tendsto_id)
  have hi := tendsto_exp_atTop.comp (ht.const_mul_atTop hr.exponent.1)
  have hl := tendsto_exp_atTop.comp (ht.atTop_div_const two_pos)
  have he : ∀ᶠ M : ℝ in atTop, 0 ≤ M ∧ 10^6 ≤ exp M ∧ threshold G ≤ exp (M/2) ∧
      2*G.V.P.U ≤ exp (r.b*M) ∧ 8 ≤ exp (r.b*M) :=
    (eventually_ge_atTop _).and ((tendsto_exp_atTop.eventually_ge_atTop _).and
      ((hl.eventually_ge_atTop _).and ((hi.eventually_ge_atTop _).and
        (hi.eventually_ge_atTop _))))
  refine (late (Variation.duration s he)).mono ?_
  rintro z hz ⟨hm,h₁,h₂,h₃,h₄⟩
  let M := s.depth z.L z.R z.j
  have hx : M ≤ (z.j:ℝ) := Variation.time hz
  have hb := hr.exponent.2.trans hd
  have hv : r.b₂ ≤ r.b := (hr.inner.2.trans
    (mul_le_of_le_one_left hr.outer.1.le (by linarith only [hd]))).trans
      (hr.outer.2.trans (mul_le_of_le_one_left hr.exponent.1.le (by linarith only [hd])))
  refine ⟨h₁.trans (exp_le_exp.mpr hx),h₂.trans ?_,?_,
    show 0 < exp (-r.b*M)^2 by positivity,
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hv) hm),?_,
    one_le_exp (mul_nonneg hr.field.1.le hm)⟩
  · change exp (M/2) ≤ exp (-r.b*M)^2*exp z.j
    rw [← exp_natCast_mul,← exp_add,exp_le_exp]
    push_cast
    linarith only [hx,mul_le_mul_of_nonneg_right hb hm]
  · change 2*G.V.P.U*exp (-r.b*M)^2 ≤ exp (-r.b*M)
    rw [neg_mul,exp_neg,sq,← mul_assoc]
    exact mul_le_of_le_one_left (by positivity)
      (by rw [← div_eq_mul_inv,div_le_one (by positivity)]; exact h₃)
  change 8*exp (-r.b*M) ≤ 1
  rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_one (by positivity)]
  exact h₄

theorem Mesh.base {G : Rig F.ν} (h : Mesh F w G) : F.Ready G.V.P w.v :=
  ⟨one_le_exp_iff.mp ((by norm_num : (1:ℝ) ≤ 10^6).trans h.large),h.smooth,
    (le_max_of_le_left (le_max_left ..)).trans h.fine,
    (mul_le_mul_of_nonneg_right (by linarith only [G.V.P.spin.size]) h.smooth.le).trans h.sensor,
    h.small⟩

theorem Mesh.point {G : Rig F.ν} (h : Mesh F w G) (x : Point 2) (hx : ‖x‖ ≤ F.ρ) :
    Wall.Sensor F G.V.P G.probe x := by
  have hh : F.Ready G.V.P (2*G.V.P.U*F.ρ) := ⟨h.base.time,h.smooth,h.base.fine,
    mul_le_mul_of_nonneg_right (by linarith only [G.V.P.spin.size]) h.smooth.le,
    by linarith only [h.sensor,h.small]⟩
  refine Gradient.point_input hh G.value le_rfl ?_ hx
  apply Nat.cast_le (α := ℝ) |>.mp
  refine le_trans ?_ (Nat.le_ceil _)
  have hn : (G.nv:ℝ) ≤ F.ρ*exp F.t := (le_max_of_le_left (le_max_right ..)).trans h.fine
  linarith only [hn,h.base.large]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central
end

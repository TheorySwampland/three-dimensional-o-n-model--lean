module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trimmed.Wall
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Place each normalized leg in the region used for exterior
screening. Both walls have the same price on the active belt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Real Set Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)


namespace Trimmed

open Source.Expansion (Series)
open Interpolate (Controlled Increment)
open Equator.Quiet.Profile.Insertion (CompactSource)
open QFTInfra.Foundation (Point)

variable {F : Frame} {w v : Window} {f f' g ω : Point 2 → ℝ} {J : Site → ℝ}
    {i : Fin 3} {a C K p D : ℝ}
open Source.Expansion (affine)
open Source.Insertion (coefficient)
open Equator.Quiet.Profile.Insertion (cut cut_one cut_zero)

variable {R E ℓ M H U Z α L q B l e : ℝ} {z : Site} {n j m k : ℕ}
    {c x : Point 2}

open Source.Cloud (leg)
open Source.Insertion (cov)
open Equator.Quiet.Profile.Price (Paid)
open Equator.Quiet.Profile.Insertion.Frame.Shell (δ)

variable {G : Primitive.Control} {Y : Shell F.ν B G}
variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {ψ : RealTest}
    {O : Set (FieldLaw 2)} {N : ℕ} {W b t u : ℝ}

def radius (F : Frame) (z : Site) := δ*Trial.radius F z

variable {mode : Endpoint.Mode}

def Cost (F : Frame) (w : Window) (a R : ℝ) (z : Site) (f ω : Point 2 → ℝ)
    (mode : Endpoint.Mode) :=
  Paid (F.region 0 (radius F z)) (F.site f)
    (Endpoint.sensor F a w.u 0 ω mode.1 f) (R^34) ∧
  Paid (F.region z (radius F z)) (F.site f)
    (Endpoint.sensor F a w.v z ω mode.2 f) (R^34)

theorem paid (h : Guard.Room F Y w M a q p C l H R f g ω z)
    (ht : t ∈ Icc (0:ℝ) 1) (hd : R⁻¹ ≤ ‖F.position z‖) (mode : Endpoint.Mode) :
    Cost F w a R z (affine f g t) ω mode := by
  have hr : 1 ≤ R := le_trans (by norm_num) h.budget.base
  have he := Guard.radial hr hd
  have hB := zero_le_one.trans h.amp
  have hl := Endpoint.actual_line h.packet hB h.pos h.data h.length h.inner h.outer h.size
  have hy : q ≤ 1/8 := by
    linarith only [show q ≤ Y.σ/2 from hl.slow,Y.reserve,Y.small.2]
  have hh : (Trial.schedule Y hB h.pos (C*R^12) (F.mass f)).T.margin*Trial.hole F Y z =
      radius F z := by
    change Y.T.margin * (Y.μ * _) = _
    rw [← mul_assoc,Y.ratio]
    rfl
  have hx : 0 < Trial.radius F z := lt_min zero_lt_one ((Guard.limits h.packet).1.1.trans_le h.inner)
  have hg := (Guard.cost h.budget (Endpoint.power h.budget h.packet.budget hB h.pos
    (F.mass f)) hx).trans he
  have hj := Trial.regular h.data h.pos ht (show Y.σ ≤ 1/8 by linarith only [Y.reserve,Y.small.2])
    (Trial.stage h.packet h.inner).2.2.1
  rw [Cost,← hh]
  exact ⟨(Endpoint.wall_bound hl (by simp) hy (h.data.uniform _ ht)
    (hj 0) hl.left mode.1).mono hg,(Endpoint.wall_bound hl (by simp) hy (h.data.uniform _ ht)
    (hj z) hl.right mode.2).mono hg⟩

def single (F : Frame) (w : Window) (a : ℝ) (f ω : Point 2 → ℝ) (z : Site)
    (mode : Endpoint.Mode) :=
  Endpoint.pair F a w.u w.v z f ω mode

theorem plain (F : Frame) (w : Window) (a : ℝ) (f ω : Point 2 → ℝ) (z : Site) :
    single F w a f ω z (false,false) = F.pair w.u w.v z f ω/a^2 := by
  rw [Source.Cloud.pair_leg]
  rfl

theorem same_sensor (h : Protected F w f f' ℓ Z j) (hu : u ∈ Ioc (0:ℝ) 1)
    (hz : ‖F.position z‖ ≤ 100*√ℓ) (flag : Bool) :
    Endpoint.sensor F a u z ω flag f = Endpoint.sensor F a u z ω flag f' := by
  cases flag
  · exact same_leg h hu hz
  simp only [Endpoint.sensor,ite_true,h.common _
    (by linarith only [hz,gap h.size] : ‖F.position z‖ ≤ ℓ/4)]

theorem single_le {ε : ℝ} (h : Cost F w a R z f ω mode)
    (hp : F.Pairing f z (radius F z) (radius F z) ε) :
    |single F w a f ω z mode| ≤ ε*(R^34)^2 :=
  (hp.cov h.1 h.2).trans_eq (by ring)
theorem local_le (h : Protected F w f f' ℓ Z j)
    (hu : w.u ∈ Ioc (0:ℝ) 1) (hv : w.v ∈ Ioc (0:ℝ) 1)
    (hi : w.a ≤ ‖F.position z‖) (hz : ‖F.position z‖ ≤ 100*√ℓ)
    (hc : Cost F w a R z f ω mode) (hc' : Cost F w a R z f' ω mode) :
    |single F w a f ω z mode - single F w a f' ω z mode| ≤ Z/ℓ^j*(R^34)^2 := by
  have h₀ := same_sensor (z := 0) (a := a) (ω := ω) h hu (by rw [Frame.position_zero,norm_zero]; positivity) mode.1
  have h₁ := same_sensor (a := a) (ω := ω) h hv hz mode.2
  have hh := hc.1
  rw [h₀] at hh
  rw [single,single,Endpoint.pair,Endpoint.pair,h₀,h₁]
  exact (h.split z hi).2 hz _ _ _ hc'.1 hc'.2 hh

theorem joint_le (h : Protected F w f f' ℓ Z j)
    (hu : w.u ∈ Ioc (0:ℝ) 1) (hv : w.v ∈ Ioc (0:ℝ) 1)
    (hi : w.a ≤ ‖F.position z‖) (hZ : 0 < Z)
    (hc : Cost F w a R z f ω mode) (hc' : Cost F w a R z f' ω mode) :
    |single F w a f ω z mode - single F w a f' ω z mode| ≤ 2*(Z/ℓ^j*(R^34)^2) := by
  rw [two_mul]
  rcases le_total (100*√ℓ) ‖F.position z‖ with hz|hz
  · have he := (h.split z hi).1 hz
    exact (abs_sub ..).trans (add_le_add (single_le hc he.2) (single_le hc' he.1))
  have hl : 0 < ℓ := lt_of_lt_of_le (by norm_num) h.size
  exact (local_le h hu hv hi hz hc hc').trans (le_add_of_nonneg_right (by positivity))

end Trimmed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end

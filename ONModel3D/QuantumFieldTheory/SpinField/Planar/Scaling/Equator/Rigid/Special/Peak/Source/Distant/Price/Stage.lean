module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Price.Connection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Record the fixed calibration radius and the common clocks needed
at a single visit. The normalized prediction bounds remain uniform
for every macroscopic aperture of the mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Fee

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {w : Window}
    {A B L ρ K M a δ ε t : ℝ} {x y c : Point 2} {f g ω : Point 2 → ℝ}
    {G : Primitive.Control}

open Equator.Quiet.Profile.Price (Paid)
open Source.Expansion (counter counter_nonneg counter_le)
open Source.Tail.Remove (Charged)
open Moment.Endpoint (sensor)
open QFTInfra.LatticeMaximalCorrelation (shift)
variable {S : Shell F.ν A G} {q p D l b r d H U X : ℝ} {z : Site}

open Source.Tail.Band (Allow)
open Source.Tail.Remove (Watch Observer)
open Source.Tail.Outer (hole)
variable {V N R n η : ℝ}

structure Stage (F : Frame) {A : ℝ} {G : Primitive.Control} (S : Shell F.ν A G)
    (w : Window) (M a q p D l b U δ : ℝ) : Prop extends Packet F S w M a q p D l where
  opening : Opening S b
  control : Allow F.ν A U
  unit : 1 ≤ U
  cap : 1 ≤ A
  enough : exp (-(G.c*M)) ≤ b/64 ∧ 5 ≤ b/64*exp M
  start : 10^8 ≤ exp F.t
  separation : (S.N:ℝ) ≤ exp F.t
  fine : F.ρ ∈ Ioc (0:ℝ) (1/10^10)
  space : exp (-(G.c*M)) ≤ 1/100000
  end_time : 8*w.L ≤ exp (G.c*M)
  small_sensor : w.u ≤ b
  rate : p ≤ δ
  margin : δ ∈ Ioc (0:ℝ) 1

variable (s : Stage F S w M a q p D l b U δ)
include s

theorem Stage.fixed : Local F S a q (G.c*M) l b := by
  obtain ⟨_,h,_⟩ := s.common
  exact ⟨s.slice,h.ready,h.slow,s.opening⟩

theorem Stage.observer (hr : 10^8 ≤ r) (hw : r ≤ 8*w.L)
    (hg : G.cost*10^33 ≤ r^δ) : Watch F a r δ :=
  Observer.watch ⟨s.primitive,s.start,s.space,hr,hw.trans s.end_time,s.slice.size,
    G.cost_pos.le,⟨s.small.1,s.small.2.trans s.rate⟩,hg⟩

theorem Stage.paid (hr : 10^8 ≤ r) (hw : r ≤ 8*w.L)
    (hg : G.cost*10^33 ≤ r^δ) (hf : PositiveSource f A) (z : Site) :
    Paid (F.region z (r/10^7)) (F.site f) (masked F a r z f)
      (S.P.A*r^(-3+2*δ)) := by
  have he := s.observer hr hw hg
  exact terminal s.fixed.ready hf hr (he.guard _ ⟨by unfold hole; linarith only [hr],le_rfl⟩)
    he.final z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Fee
end

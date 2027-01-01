module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Price.Stage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At a point of small local dose the magnetic endpoint has a
direct charge. The scalar endpoint is replaced by the mask at
the full local radius. -/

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

structure Dose (F : Frame) (f : Point 2 → ℝ) (z : Site) (r d σ : ℝ) : Prop where
  interval : d ∈ Ioc (0:ℝ) 1
  volume : d*r^3 ≤ 1
  field : ∀ y, dist y (F.position z) ≤ r/10^5 → f y ≤ d
  slope : ∀ y, dist y (F.position z) ≤ 1 →
    |f y-f (F.position z)| ≤ d*dist y (F.position z)^σ

variable (s : Stage F S w M a q p D l b U δ) (hf : PositiveSource f A)
    (hr : 10^10 ≤ r) (hw : r ≤ 8*w.L) (hd : Dose F f z r d S.σ)
include s hf hr hd

theorem Stage.magnetic :
    Paid (F.region z (r/10^7)) (F.site f) (sensor F a w.v z ω true f)
      (point S b * d) := by
  have hl := s.aperture.trans (s.inner.trans s.small_sensor)
  have h := s.fixed.ready.extend (hl.trans s.fixed.margin)
    (by linarith only [s.opening.inner])
  have hp := h.paid_magnetic hf z
  change Paid _ _ (f (F.position z) • F.point (F.position z)) _
  refine ((hp.smul _).extend (F.region_mono z
    (by linarith only [hr,s.opening.inner] : S.T.margin*b ≤ r/10^7))).mono ?_
  rw [abs_of_nonneg (hf.range _).1,mul_comm (point S b)]
  exact mul_le_mul_of_nonneg_right (hd.field _ (by rw [dist_self]; linarith only [hr])) hp.nonneg

include hw in
theorem Stage.restored (hX : 1 ≤ X) (hc : |F.correction 1 z ω| ≤ X*a) :
    Paid (F.region z (r/10^7)) (F.site f)
      (sensor F a w.v z ω false f - masked F a r z f)
      (totalCost S b U δ * X * d * r^δ) :=
  restore_charge s.slice.size (charge s.cap s.toPacket s.control s.unit s.opening s.enough
    s.small_sensor s.margin le_rfl s.rate le_rfl hr hw hd.interval hd.volume hf hd.field hd.slope
    hX hc ⟨s.aperture,s.inner⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Fee
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Price.Marks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Separate the common center price and the geometry of a large
mark from the choice of the second endpoint. Both insertions see
the same exterior blank. -/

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

variable {k φ : ℝ} {m : Endpoint.Mode}
open Source.Insertion (cov)
open Source.Tail.Outer (Estimate)

structure Zone (F : Frame) {A : ℝ} {G : Primitive.Control} (S : Shell F.ν A G)
    (w : Window) (M a q p D l b U δ : ℝ) (f ω : Point 2 → ℝ)
    (z : Site) (k H X : ℝ) : Prop extends Stage F S w M a q p D l b U δ where
  positive : PositiveSource f A
  holder : 0 ≤ H
  regular : ∀ y, Source.Cloud.Regular f y S.σ H b
  budget_one : 1 ≤ X
  central : |F.correction 1 0 ω| ≤ X*a
  remote : |F.correction 1 z ω| ≤ X*a
  radius : 10^10 ≤ k
  distance : ‖F.position z‖ = k
  limit : k ≤ 4*w.L

namespace Zone

variable (h : Zone F S w M a q p D l b U δ f ω z k H X)
include h

theorem cost_pos : 0 < bound S b H * X :=
  mul_pos (zero_lt_one.trans_le (bound_one ..)) (zero_lt_one.trans_le h.budget_one)

theorem origin (flag : Bool) :
    Charged F f z (sensor F a w.u 0 ω flag f) (bound S b H * X) k :=
  h.fixed.charged h.positive ⟨h.aperture.trans h.inner,h.small_sensor⟩ h.holder (h.regular _)
    h.budget_one h.central (by linarith only [h.radius]) h.distance flag

theorem coupling (hr : 10^10 ≤ r) (hk : r ≤ k) :
    F.Pairing f z (r/10^7) (r/10^7) S.D :=
  pair h.toPacket h.positive h.separation (by linarith only [hr]) (hk.trans_eq h.distance.symm)

theorem near (m : Endpoint.Mode) :
    |Endpoint.pair F a w.u w.v z f ω m| ≤ S.D*(bound S b H * X)*(bound S b H * X) := by
  have he := h.fixed.price h.positive ⟨h.aperture,h.inner.trans h.small_sensor⟩ h.holder
    (h.regular _) h.budget_one h.remote m.2
  exact value (h.coupling h.radius le_rfl) (by linarith only [h.radius]) (h.origin m.1)
    (he.extend (F.region_mono z (by linarith only [h.radius])))

end Zone

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Fee
end

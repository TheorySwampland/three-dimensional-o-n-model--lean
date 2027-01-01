module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Price.Zone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A local magnetic endpoint is paid in its own right. With a
scalar endpoint the only remaining long-distance term is the
covariance of the full central reading with a distant mask. -/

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

namespace Zone

variable (h : Zone F S w M a q p D l b U δ f ω z k H X)
    (hr : 10^10 ≤ r) (hk : r ≤ k)
    (hd : Dose F f z r d S.σ)
include h hr hk hd

theorem magnetic (hm : m.2 = true) :
    |Endpoint.pair F a w.u w.v z f ω m| ≤ S.D*(bound S b H * X)*(point S b * d) := by
  rw [Endpoint.pair,hm]
  exact value (h.coupling hr hk) (by linarith only [hr]) (h.origin m.1)
    (h.toStage.magnetic h.positive hr hd)

variable (hg : G.cost*10^33 ≤ r^δ)
include hg

theorem reduce (hm : m.2 = false)
    (he : |cov F f (sensor F a w.u 0 ω m.1 f) (masked F a r z f)| ≤ V) :
    |Endpoint.pair F a w.u w.v z f ω m| ≤
      S.D*(bound S b H * X)*(totalCost S b U δ * X*d*r^δ) + V := by
  have hw : r ≤ 8*w.L := by linarith only [hk,h.limit,h.radius]
  have hc := h.toStage.paid (by linarith only [hr] : 10^8 ≤ r) hw hg h.positive z
  have ht := h.toStage.restored h.positive hr hw hd h.budget_one h.remote
  rw [Endpoint.pair,hm]
  exact triangle (h.coupling hr hk)
    ((h.origin m.1).here.extend (F.region_mono 0 (by linarith only [hr]))) hc ht he

theorem middle (hm : m.2 = false) :
    |Endpoint.pair F a w.u w.v z f ω m| ≤
      S.D*(bound S b H * X)*(totalCost S b U δ * X*d*r^δ) +
      S.D*(bound S b H * X)*(S.P.A*r^(-3+2*δ)) := by
  have hw : r ≤ 8*w.L := by linarith only [hk,h.limit,h.radius]
  have ht : 10^8 ≤ r := by linarith only [hr]
  exact h.reduce hr hk hd hg hm (value (h.coupling hr hk) ht (h.origin m.1)
    (h.toStage.paid ht hw hg h.positive z))

end Zone

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Fee
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Price.Pair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The final masked scalar sees the strict gain outside the last
source scale, with the original partition function canceled. -/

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
    (hg : G.cost*10^33 ≤ k^δ)
    (hb : 1 ≤ B) (hs : Unit.Sparse B f)
include h hg hb hs

theorem exterior : Unit.Large F z f (Source.Reference.scalar F a) A B k (k^(-3+2*δ)) U := by
  have hr : 10^8 ≤ k := by linarith only [h.radius]
  have hw : k ≤ 8*w.L := by linarith only [h.limit,h.radius]
  have h₁ := h.observer hr hw hg
  have ht : 1/1000 ≤ hole k := by unfold hole; linarith only [hr]
  exact ⟨h.positive,h.cap,hb,hs,h.fixed.ready.time,h.fine,h.control,h.unit,h₁.distant,
    (h₁.guard (hole k) ⟨ht,le_rfl⟩).2.2.1,h₁.final,h.distance⟩

theorem far (hd : Dose F f z k d S.σ) (hm : m.2 = false) (ho : Source.Tail.Outer.Estimate F.ν φ L N)
    (ht : N ≤ exp F.t) (hr : N ≤ k/B) :
    |Endpoint.pair F a w.u w.v z f ω m| ≤
      S.D*(bound S b H * X)*(totalCost S b U δ * X*d*k^δ) +
      2*L*(bound S b H * X)*U*k^(-3+2*δ)*(k/B)^(-φ) := by
  exact h.reduce h.radius le_rfl hd hg hm
    ((h.exterior hg hb hs).cov S.P.free (h.origin m.1) ho ht hr)

end Zone

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Fee
end

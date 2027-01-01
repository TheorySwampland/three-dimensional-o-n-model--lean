module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Mask.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Charge.Aperture
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Move the puncture of a magnetic point to a disjoint tensor site.
The price still applies on every enclosing finite graph, so the
central mark can be inserted later. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Mask

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Selection.Speed (spacing)
open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative tsupport_axisDerivative_subset)
open Insertion (Frame kernel kernel_smooth kernel_compact kernel_zero PositiveSource Pricing expense)
open scoped Topology ContDiff

variable {F : Frame} {ρ B C K : ℝ} {x y : Point 2} {i : Fin 3}
    {z : Site} {D : Finset Site}
open Selection.Observation.Estimate.Single (spin)
open Insertion (Rate rate)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg leg_pos)
variable {ν : State} {u M : ℝ} {n : ℕ} {f : Point 2 → ℝ}

open Price (Paid)
open Frame (transferCost transferCost_pos)
open Selection.Observation.Estimate.Discrete (Raw vector tensor diff)
open Rigid.Special.Source.Flux (speed)
open Rigid.Special.Source.Insertion (point_bounded)

variable {P : Pricing F.ν B} {d r v L H b : ℝ} {U : Raw} {X : Observable}
    {c : Costs F.ν} {j : Fin 3}

variable {Y : Observable} {A : Site → ℝ}
open Price (Hole Packing Charged)
open Insertion (cut cut_one cut_zero CompactSource)
variable {p q : Hole} {w : Site} {I J : Finset Site}
variable {g : Gauge F.ν B} {T : Count.Table}

def openingPrice (g : Gauge ν B) (L b r : ℝ) :=
  g.price.A * (L/b^3) * (g.cost*b^(3/2:ℝ)) +
    g.price.A * (g.price.K*b^(-(3/4:ℝ))) *
      (g.price.A * (L/b^3)) * (expense (8*r)*g.price.C)

theorem Room.point (h : Room F z w b u r) (hb : Fine F g b) (hr : 8*r ≤ 1)
    (hf : PositiveSource f B) (hx : ‖x‖ ≤ F.ρ) (hy : IsBoundedObservable Y)
    (hs : DependsOn Y (box (Count.inner (exp F.t) b) : Set Site))
    (hy' : b^3 * prediction Y (Count.inner (exp F.t) b) ≤ L) :
    Paid (F.region z r) (F.site f)
      (F.mask u w f (shift z (F.point x) * shift w Y) -
        F.mask r z f (shift z (F.point x) * shift w Y)) (openingPrice g L b r) := by
  have ht := hb.ready
  have h₀ := ht.extend hb.space hb.small
  have h₁ := h₀.segment le_rfl le_rfl hb.small
  have hp := hb.sensor hx
  have hb' := h.positive
  have hr' := h.order.1.trans h.order.2
  have hl := dependsOn_box_mono (Frame.inner_mono F.t hb.space) hp.localize
  obtain ⟨_,hZ⟩ := h₁.fits le_rfl z hp.bounded hl
  obtain ⟨_,hW⟩ := h₁.fits le_rfl w hy hs
  have he := Room.exchange (P := g.price) h hZ hW (h₀.extend hr' hr) hf
    (hb.open_point hx (hf.blank F u w) z)
  have hx' := hp.price b ⟨hb.space,by linarith only [hb.small]⟩
  have hh : prediction Y (Count.inner (exp F.t) b) ≤ L/b^3 :=
    (le_div_iff₀ (by positivity)).mpr ((mul_comm ..).le.trans hy')
  have hL := (mul_nonneg (pow_nonneg hb'.le 3) (prediction_nonneg ..)).trans hy'
  have ha := g.price.wall.pos
  have hk := g.price.spin.positive
  have hc := g.price.field.positive
  have hg := g.positive
  have hd := hb'.trans_le hr'
  refine he.mono ?_
  unfold openingPrice expense
  simp only [Hole.charge]
  have hz := prediction_nonneg (F.point x) (Count.inner (exp F.t) b)
  have hw := prediction_nonneg Y (Count.inner (exp F.t) b)
  gcongr

theorem Room.tensor (h : Room F z w b u r) (hb : Fine F g b) (hr : 8*r ≤ 1)
    (hf : PositiveSource f B) (hx : ‖x‖ ≤ F.ρ)
    (ht : Insertion.Entries (exp F.t) b L T) (i j : Fin 3) :
    Paid (F.region z r) (F.site f)
      (F.mask u w f (shift w (T i j) * shift z (F.point x)) -
        F.mask r z f (shift w (T i j) * shift z (F.point x))) (openingPrice g L b r) := by
  rw [mul_comm]
  exact h.point hb hr hf hx (ht.scalar i j).bounded (ht.support i j) (ht.price i j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Mask
end

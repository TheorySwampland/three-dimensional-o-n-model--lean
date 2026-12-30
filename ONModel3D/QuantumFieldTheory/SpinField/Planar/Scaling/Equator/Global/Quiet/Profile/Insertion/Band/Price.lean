module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Band.Packet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The physical magnetic band has two costs after its leading
spin is removed. The constant-source term gains the single-leg
power and only the oscillation term pays the ordinary spin price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion

open NonGaussian Real Set Stress.Fixed
open Equator.Window.Ramp.Budget.Plan.Scale (State leg_pos)
open Selection.Observation.Estimate.Single (spin)
open Rigid.Special.WallFilter (Reading Polar)
open QFTInfra.Foundation (Point)

def Rate.bandPrice {ν : State} (T : Rate ν) (C a r u w x B e : ℝ) :=
  B * T.price C a r u w x +
    (1+T.E.B) * T.trace C * T.K * a * u^(-r) * w^(-T.β) * e

namespace Frame

structure Transition (F : Frame) (T : Rate F.ν) (u v C a r x : ℝ) : Prop where
  time : 0 ≤ F.t
  cost : 0 ≤ C
  size : 0 ≤ a
  power : r ∈ Icc 0 1
  adjacent : v ∈ Icc u (2*u)
  prepared : Count.Prepared (exp F.t) u (64^4*C*a*u^(-r)) (C*exp (-x)) F.A F.defect
  difference : |F.count u - F.count v| ≤ T.trace C * a * u^(-r) + T.noise C * exp (-x)
  fixed : ∀ w ∈ Ioc (0:ℝ) 1, 64*(T.E.c:ℝ)*u ≤ w →
    prediction (F.reversed u v 0 - (F.count u-F.count v) • spin 0) ⌊w*exp F.t⌋₊ /
      amp F.ν F.t ≤ T.price C a r u w x

variable {F : Frame} {T : Rate F.ν} {u v C a r x w B K E : ℝ} {z : Site} {f : Point 2 → ℝ}

theorem transition (T : Rate F.ν) {M c : ℝ} (ht : 0 ≤ F.t)
    (p : Primitive F.ν F.V (exp F.t) M c C r a F.A)
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hr : r ∈ Icc 0 1)
    (hu : u ∈ Ioc 0 1) (hv : v ∈ Icc u (2*u)) (hR : 128 ≤ u*exp F.t)
    (hM : u/64 ∈ Icc (exp (-(c*M))) (exp (c*M))) (hp : Polar F.V)
    (hV : ∀ i, Reading F.ν (u/64*exp F.t/2) (F.V i)) :
    F.Transition T u v C a r (c*M) := by
  have h := F.contact T ht p hC ha hr hu hv hR hM hp hV
  exact ⟨ht,hC,ha,hr,hv,Count.prepare T.E.test.free p (exp_pos _) hu hR hr hC ha hM hp hV,
    h.1,fun w hw he => (h.2 w hw he 0).2⟩

theorem Transition.packet_price (p : F.Transition T u v C a r x)
    (hρ : 0 < F.ρ) (h : Edge K) (hK : 0 < K) (hm : F.ρ + exp (-F.t) ≤ u/2)
    (hf : PositiveSource f B) (he : F.Oscillation z u f E)
    (hw : w ∈ Ioc (0:ℝ) 1) (hs : 64*(T.E.c:ℝ)*u ≤ w) :
    prediction (F.packet u v z f) ⌊w*exp F.t⌋₊ ≤
      T.bandPrice C a r u w x B (F.loss u B K E) := by
  have g := p.prepared
  have hu := g.radius.1
  have h₀ : 1 ≤ 64*(T.E.c:ℝ) := by
    have hc : (16:ℝ) ≤ T.E.c := by exact_mod_cast T.E.size
    linarith only [hc]
  have hl : 1 ≤ w*exp F.t := by
    have hh := (le_mul_of_one_le_left hu.le h₀).trans hs
    linarith only [g.room,mul_le_mul_of_nonneg_right hh (exp_pos F.t).le]
  have hh := (Count.outer_gain T.E (exp_pos _) g.room hw.1 hl hs).1
  have hp := T.E.opposite_price (F.bandError u v z f) (Count.inner_bounds g.room).1 hh
    g.scalar g.inner_scalar 0
  have hb := (hf.range 0).1.trans (hf.range 0).2
  have hd := loss_nonneg hρ hu hb hK (he.nonneg hu)
  have hg := Count.charge_le (exp_pos _) g.room hd
    (fun _ hy => bandError_le hρ h hK hu p.adjacent.1 g.room hm hf he hy) F.A
  have hc : Count.charge (Count.inner (exp F.t) u) (F.bandError u v z f) F.A ≤
      Count.volumeCost * F.loss u B K E * (64^4*C*a*u^(-r)) := by
    refine hg.trans ?_
    exact le_trans (le_of_eq (by ring) : _ ≤ Count.volumeCost * F.loss u B K E *
      (u^3 * prediction F.A (Count.inner (exp F.t) u)))
      (mul_le_mul_of_nonneg_left g.price (mul_nonneg Count.volumeCost_pos.le hd))
  have hE := T.E.positive
  have h₁ := Count.volumeCost_pos
  have h₂ := p.cost
  have h₃ := p.size
  unfold Rate.bandPrice
  refine packet_le g.scalar.bounded hf (p.fixed w hw hs) ?_
  rw [div_le_iff₀ (amp_pos ..)]
  exact hp.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hc (by positivity))
    (T.magnetic _ p.time _ hw hl) (leg_pos T.E.test.free _).le (by positivity)).trans_eq
      (by unfold Rate.trace; ring))

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion
end

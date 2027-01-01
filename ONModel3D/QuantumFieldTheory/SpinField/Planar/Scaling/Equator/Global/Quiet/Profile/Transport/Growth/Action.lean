module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Growth.Gauge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the actual transfer exponent of the point to choose the buffer from
the translating stress, then absorb every local replacement error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward.Growth

open Filter Real Set
open scoped Topology

variable {M T f g : ℕ → ℝ} {x y z K p q r : ℝ}

open Critical NonGaussian MeasureTheory Stress.Fixed
open Window.Ramp.Budget.Plan.Scale (State)
open Insertion (expense Pricing)
variable {ν : State} {B : ℝ} {s : Scales} {c : Costs ν} {κ : Primitive.Control}
    {σ : ℝ} {D N : ℕ → ℝ}

variable (h : Reserve s c κ p σ)
include h

theorem remainder :
    Pay s.deep (-(1024*s.w)) (fun i => c.remainder (s.small i) (s.region i/64)) := by
  have hv := s.region_rate.div_const (by norm_num : (0:ℝ)<64)
  let τ := c.rate
  have h₁ := (((hv.rpow (-τ.β)).pay.left (τ.K*128^τ.E.α)).mul
    (((s.small_rate.div hv).rpow τ.E.α).pay))
  have h₂ := (((s.small_rate.rpow (1/4)).pay.left (2*c.B)).left (1+c.A))
  refine (h₁.weaken s.large ?_).add (h₂.weaken s.large ?_)
  · unfold τ
    linarith only [h.contact,s.w_pos]
  linarith only [s.mesh,s.w_pos]

theorem action (hd : Pay s.deep (32*s.w) D) (g : Gauge ν B)
    (L C : ℝ) (hc : 0 < K) :
    Pay s.deep (-(512*s.w)) (fun i => actionCost g c L (C*exp (-(κ.c*s.deep i/2)))
      (motionCost (D i)) (s.small i) (s.small i^2) (K*s.small i) (s.region i)) := by
  have hA := motion s hd
  have hρ := (s.small_rate.pow 2).pay
  have hr := s.small_rate.left hc
  have hT : Pay s.deep (-(κ.c/2)) (fun i => C*exp (-(κ.c*s.deep i/2))) := by
    refine ((negative s.deep (κ.c/2)).pay.left C).change (.of_forall fun i => ?_)
    rw [div_mul_eq_mul_div]
  have h₁ := (hA.mul hρ).mul ((s.region_rate.rpow (-(7/4))).pay.left g.cost)
  have hc₁ := ((hr.rpow (1/2)).pay.left g.cost).weaken s.large
    (by linarith only [s.mesh,s.w_pos] : 1/2*(-s.b) ≤ -(1024*s.w))
  have hh := (hT.left (liftCost g.price)).weaken s.large
    (by linarith only [h.primitive,s.mesh,s.w_pos] : -(κ.c/2) ≤ -(1024*s.w))
  have h₂ := hA.mul (hc₁.add hh)
  have h₃ := (hA.mul hρ).mul (((s.region_rate.rpow (-(3/4))).pay.left g.cost).left (c.first L))
  have ht := (remainder h).left (c.first L)
  have hv := (((hr.rpow (3/2)).pay.left g.cost).left (c.first L)).weaken s.large
    (by linarith only [s.mesh,s.w_pos] : 3/2*(-s.b) ≤ -(1024*s.w))
  have h₄ := hA.mul (hv.add (ht.left (liftCost g.price)))
  have h₅ := (hA.mul (ht.left (liftCost g.price))).left 3
  have h₆ := hA.mul (((s.small_rate.rpow (1/4)).pay.left (c.second L*c.B)).left (liftCost g.price))
  refine Pay.add (Pay.add (Pay.add (Pay.left (Pay.add (h₁.weaken s.large ?_)
    (h₂.weaken s.large ?_)) 3) (Pay.add (h₃.weaken s.large ?_) (h₄.weaken s.large ?_)))
    (h₅.weaken s.large ?_)) (h₆.weaken s.large ?_)
  all_goals norm_num; linarith only [s.mesh,s.w_pos]

theorem local_fee (hd : Pay s.deep (32*s.w) D) (g : Gauge ν B)
    (L C J H : ℝ) (hc : 0 < K) :
    Pay s.deep (-(512*s.w)) (fun i =>
      localCost g c L (C*exp (-(κ.c*s.deep i/2))) J H (D i)
        (s.small i) (s.small i^2) (K*s.small i) (s.region i)) := by
  have ha := action h hd g L C hc
  have hb := ((layers s hd g J c.H hc).left 3).left 3
  exact ((ha.add hb).left B).add (correction s hd g H (c.first L))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward.Growth
end

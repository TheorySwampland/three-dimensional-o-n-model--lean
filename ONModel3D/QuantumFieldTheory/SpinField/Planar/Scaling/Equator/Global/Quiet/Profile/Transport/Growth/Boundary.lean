module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Growth.Record
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The inner and outer estimates use different prices of the same mark.
The price at the outer wall grows only with the larger aperture. -/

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

open Insertion (Frame)
open Frame (Shell)
open Selection.Observation.Estimate.Discrete (Raw)
variable {Λ : Shell ν B κ} {Y : ℕ → Observable} {V : ℕ → Fin 3 → Observable}
    {U : ℕ → Raw} {J L A H C : ℝ}

namespace Record

variable {a : Record ν B κ} (h : Reserve s a.c κ a.p a.Λ.σ)
    (ht : ∀ᶠ i in atTop, 16*s.b*s.deep i ≤ T i)
    (Y : ℕ → Observable) (V : ℕ → Fin 3 → Observable) (U : ℕ → Raw)
include h ht

theorem mark (hq : Factor s.deep x f) (hx : -(32*s.w) ≤ x)
    (hn : Pay s.deep (100*s.w) N) (hn' : Pay s.deep (4*s.q) D) :
    Pay s.deep (-s.q) (fun i => (a.engine s i (T i) (Y i) (V i) (U i)).markCost
      (f i) (N i) (D i)) := by
  have he := ward h (blank s hq hx B a.A) ht (hn.left (a.Z+1)) a.g
    a.L a.K a.J a.A a.H a.radius
  exact (he.weaken s.large (neg_le_neg s.second)).add (exterior h hn' a.C a.A a.T)

theorem denominator :
    Pay s.deep (-s.q) (fun i => (a.engine s i (T i) (Y i) (V i) (U i)).denominatorCost) := by
  have hd := s.size_rate.pay.weaken s.large (by linarith only [s.first,s.second,s.w_pos] :
    s.e ≤ 32*s.w)
  have hn := s.fix 1 (by linarith only [s.w_pos] : 0 ≤ 100*s.w)
  have he := ward h hd ht hn a.g a.L a.K a.J a.A a.H a.radius
  have hh := s.fix 1 (by linarith only [s.q_pos] : 0 ≤ 4*s.q)
  exact (he.weaken s.large (neg_le_neg s.second)).add (exterior h hh a.C a.A a.T)

theorem scalar_mark :
    Pay s.deep (-s.q) (fun i =>
      (a.engine s i (T i) (Y i) (V i) (U i)).markCost (s.hole i)
        (a.g.price.A*(a.scalar s i/(s.region i)^3))
        (a.g.price.A*(a.scalar s i/(s.hole i/4)^3))) := by
  have hn := ((a.scalar_rate s).div (s.region_rate.pow 3)).left a.g.price.A
  have hp := ((a.scalar_rate s).div
    ((s.hole_rate.div_const (by norm_num : (0:ℝ)<4)).pow 3)).left a.g.price.A
  refine mark h ht Y V U s.hole_rate ?_ (hn.weaken s.large ?_) (hp.weaken s.large ?_)
  all_goals norm_num; linarith only [s.first,s.second,s.w_pos]

theorem point_mark :
    Pay s.deep (-s.q) (fun i =>
      (a.engine s i (T i) (Y i) (V i) (U i)).markCost (s.magnetic i)
        (a.g.cost*(s.region i)^(-(3/4:ℝ))) (a.g.cost*((1/8:ℝ)^(-(3/4:ℝ))))) := by
  have hn := (s.region_rate.rpow (-(3/4))).pay.left a.g.cost
  exact mark h ht Y V U s.magnetic_rate le_rfl
    (hn.weaken s.large (by linarith only [s.w_pos]))
    (s.fix _ (by linarith only [s.q_pos]))

end Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward.Growth
end

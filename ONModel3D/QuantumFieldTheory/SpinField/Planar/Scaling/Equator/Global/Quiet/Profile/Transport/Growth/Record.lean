module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Growth.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Scale.Estimate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Parameters shared by all test sources and samples on one physical chart.
Only the explicit factors in the frame and the engine vary along a visit. -/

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

structure Record (ν : State) (B : ℝ) (κ : Primitive.Control) where
  g : Gauge ν B
  c : Costs ν
  Λ : Shell ν B κ
  L : ℝ
  K : ℝ
  J : ℝ
  A : ℝ
  H : ℝ
  p : ℝ
  C : ℝ
  T : ℝ
  k : ℕ
  n : ℕ
  m : ℕ
  Z : ℝ
  price : ℝ
  fee : ℝ
  polar : ℝ
  exchange : ℝ

def chart (ν : State) (t u : ℝ) (Y : Observable) (V : Fin 3 → Observable) : Frame :=
  ⟨ν,t,u^2,Y,V⟩

namespace Record

variable (a : Record ν B κ)

def engine (s : Scales) (i : ℕ) (t : ℝ) (Y : Observable) (V : Fin 3 → Observable) (U : Raw) :
    Engine (chart ν t (s.small i) Y V) B :=
  ⟨a.g,a.c,U,s.small i,a.c.needed*s.small i,s.region i,s.gate i,s.size i,s.window i,
    a.L,a.K*exp (-(κ.c*s.deep i/2)),a.J,a.A,a.H,κ.cost*exp (-(κ.c*s.deep i)),
    a.p,a.C,a.T*s.size i,a.k,a.n,a.m,a.Z⟩

def budget (s : Scales) (i : ℕ) := a.price*s.size i

def scalar (s : Scales) (i : ℕ) := (64^4*κ.cost*a.fee)*s.size i

def Rates (s : Scales) := Reserve s a.c κ a.p a.Λ.σ

theorem radius : 0 < a.c.needed := by
  have he : (16:ℝ) ≤ a.c.rate.E.c := by exact_mod_cast a.c.rate.E.size
  unfold Costs.needed
  linarith only [he]

theorem budget_rate (s : Scales) : Pay s.deep s.e (a.budget s) :=
  s.size_rate.pay.left _

theorem scalar_rate (s : Scales) : Pay s.deep s.e (a.scalar s) :=
  s.size_rate.pay.left _

end Record

theorem exterior (h : Reserve s c κ p σ) (hn : Pay s.deep (4*s.q) N)
    (C H J : ℝ) :
    Pay s.deep (-s.q) (fun i => exteriorCost C p (s.window i) (s.size i) (N i) H
      (J*s.size i)) := by
  have hv := (((s.size_rate.pay.left 1280).div s.window_rate).rpow
    (zero_le_one.trans h.power.1.le)).left C
  have hm := hv.mul hn
  have hh := (((s.window_rate.pay.left 10890).left H).left Count.volumeCost).mul
    (s.size_rate.pay.left J)
  refine (((hm.mul hh).left 3).left 3).weaken s.large ?_
  linarith only [h.spread,s.target,s.positive,mul_le_mul_of_nonneg_right h.power.2 s.positive.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward.Growth
end

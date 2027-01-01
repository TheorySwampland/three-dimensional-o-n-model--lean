module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Growth.Factor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Five separated exponential scales. The field of view and the observation
radius sit strictly inside the margins from the two transfer estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward.Growth

open Filter Real Set
open scoped Topology

variable {M T f g : ℕ → ℝ} {x y z K p q r : ℝ}

structure Scales where
  deep : ℕ → ℝ
  b : ℝ
  w : ℝ
  q : ℝ
  e : ℝ
  large : Tendsto deep atTop atTop
  positive : 0 < e
  target : 1024*e ≤ q
  annular : 16*q ≤ w
  mesh : 16384*w ≤ b

namespace Scales

variable (s : Scales)

theorem q_pos : 0 < s.q := by linarith only [s.positive,s.target]
theorem w_pos : 0 < s.w := by linarith only [s.q_pos,s.annular]
theorem b_pos : 0 < s.b := by linarith only [s.w_pos,s.mesh]
theorem first : s.e ≤ s.q := by linarith only [s.target,s.positive]
theorem second : s.q ≤ s.w := by linarith only [s.annular,s.q_pos]

def small (i : ℕ) := exp (-(s.b*s.deep i))
def window (i : ℕ) := exp (s.w*s.deep i)
def hole (i : ℕ) := exp (-(s.q*s.deep i))
def size (i : ℕ) := exp (s.e*s.deep i)
def magnetic (i : ℕ) := exp (-((32*s.w)*s.deep i))
def gate (i : ℕ) := s.magnetic i/10^5
def region (i : ℕ) := s.gate i/10^8

theorem small_rate : Factor s.deep (-s.b) s.small := negative ..
theorem window_rate : Factor s.deep s.w s.window := pure ..
theorem hole_rate : Factor s.deep (-s.q) s.hole := negative ..
theorem size_rate : Factor s.deep s.e s.size := pure ..
theorem magnetic_rate : Factor s.deep (-(32*s.w)) s.magnetic := negative ..
theorem gate_rate : Factor s.deep (-(32*s.w)) s.gate :=
  s.magnetic_rate.div_const (by norm_num : (0:ℝ) < 10^5)
theorem region_rate : Factor s.deep (-(32*s.w)) s.region :=
  s.gate_rate.div_const (by norm_num : (0:ℝ) < 10^8)

theorem fixed_rate (K : ℝ) : Pay s.deep s.e (fun _ => K) :=
  (fixed ..).weaken s.large s.positive.le

theorem fix (K : ℝ) (hp : 0 ≤ p) : Pay s.deep p (fun _ => K) :=
  (fixed ..).weaken s.large hp

theorem endgame (h : Pay s.deep (-(2*s.e)) f) :
    ∀ᶠ i in atTop, f i ≤ 1/s.size i := by
  filter_upwards [h.finish s.large (by linarith only [s.positive] : -(2*s.e) < -s.e)] with i hi
  rwa [size,one_div,← exp_neg,← neg_mul]

end Scales

open Critical NonGaussian MeasureTheory Stress.Fixed
open Window.Ramp.Budget.Plan.Scale (State)
variable {ν : State} {B : ℝ} {s : Scales}

structure Reserve (s : Scales) (c : Costs ν) (κ : Primitive.Control) (p σ : ℝ) : Prop where
  contact : (32*(c.rate.β+c.rate.E.α)+2048)*s.w ≤ c.rate.E.α*s.b
  primitive : 64*s.b ≤ κ.c
  polar : (16+4*κ.δ)*s.q ≤ 128*κ.δ*s.w
  spread : 16*s.q ≤ (p-1)*s.w
  power : p ∈ Ioc (1:ℝ) (9/8)
  shrink : 16*s.e ≤ σ*s.q

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward.Growth
end

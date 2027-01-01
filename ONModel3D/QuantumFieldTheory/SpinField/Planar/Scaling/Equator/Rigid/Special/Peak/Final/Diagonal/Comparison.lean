module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Diagonal.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Diagonal.Shape
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pointwise comparison data for the smoothing step.
The two source prices use respectively the large comparison
region and the much smaller curvature band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Diagonal

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Metric
variable {x y c : Point 2} {τ δ m n r v ε H A E J K h : ℝ}

open Equator.Quiet.Profile (codim)
open Source.Lattice (chartDecay chartDecay_pos)
open Optics (Constants)
variable {d : Point 2} {B G : ℝ}

def reference (F : Frame) (w : Window) (n t s : ℝ) (y : Point 2) :=
  leg F w t s 0 y + mask n t s y * (leg F w t s (-y) y - leg F w t s 0 y)

def observed (F : Frame) (w : Window) (t s : ℝ) (c y : Point 2) :=
  Phase.test F w.L c * leg F w t s c y

structure Comparison (F : Frame) (w : Window) (t s n v τ δ ε h B G H K : ℝ) : Prop where
  range : Range n v t s
  start : 0 ≤ F.t
  width : exp (4*n)+1 ≤ w.L
  hole : w.u ∈ Ioc (0:ℝ) 1
  local_power : τ ∈ Ioc (0:ℝ) 1
  far_power : δ ∈ Ioc (0:ℝ) (1/2)
  power : 2*δ ≤ ε
  radius : h ∈ Ioc (0:ℝ) 1
  broad : Price F w t s (exp (4*n)) K
  narrow : Price F w t s (exp v) G
  constant : Optics.Constants F.ν B
  positive : 0 ≤ H
  distant : Remote F w t s (exp (n/16)) H ε

def sensorLoss (u τ K h n : ℝ) :=
  K*(u^(-τ)+1+2*(2*exp (4*n))^4)*h^(1/2:ℝ)

def centerLoss (u τ G n : ℝ) := G*(u^(-τ)+1)*exp (-(n/16))

def farLoss (B G H n δ : ℝ) := (B^3*H*16+G)*exp (-(δ*n/8))

def price (u n τ δ h B G H K : ℝ) :=
  sensorLoss u τ K h n + centerLoss u τ G n + farLoss B G H n δ

namespace Comparison

variable (p : Comparison F w t s n v τ δ ε h B G H K)
include p

theorem volume : 1 ≤ w.L := (le_add_of_nonneg_left (exp_pos _).le).trans p.width

theorem width_pos : 1 ≤ exp (4*n) := one_le_exp (by linarith only [p.range.wide])

theorem open_near (hy : ‖y‖ ≤ exp (2*n)) (hc : ‖y+c‖ ≤ h) :
    Phase.test F w.L c = 1 ∧ ‖c‖ ≤ exp (4*n) := by
  have hl : 1+exp (2*n) ≤ exp (4*n) := by
    have he := add_one_le_exp (2*n)
    rw [show 4*n = 2*n+2*n by ring,exp_add]
    nlinarith only [he,p.range.wide]
  have hh := norm_sub_le (y+c) y
  rw [add_sub_cancel_left] at hh
  have hn : ‖c‖ ≤ exp (4*n) :=
    hh.trans ((add_le_add (hc.trans p.radius.2) hy).trans hl)
  exact ⟨open_test p.start p.width (exp_pos _).le hn,hn⟩

theorem sensor_price : 0 ≤ sensorLoss w.u τ K h n := by
  have h₀ := p.broad.positive
  have h₁ := p.hole.1
  have h₂ := p.radius.1
  unfold sensorLoss
  positivity

theorem center_price : 0 ≤ centerLoss w.u τ G n := by
  have h₀ := p.narrow.positive
  have h₁ := p.hole.1
  unfold centerLoss
  positivity

theorem far_price : 0 ≤ farLoss B G H n δ := by
  have h₀ := p.narrow.positive
  have h₁ := p.positive
  have h₂ := zero_le_one.trans p.constant.price.1
  unfold farLoss
  positivity

theorem nonnegative : 0 ≤ price w.u n τ δ h B G H K :=
  add_nonneg (add_nonneg p.sensor_price p.center_price) p.far_price

end Comparison

end Diagonal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end

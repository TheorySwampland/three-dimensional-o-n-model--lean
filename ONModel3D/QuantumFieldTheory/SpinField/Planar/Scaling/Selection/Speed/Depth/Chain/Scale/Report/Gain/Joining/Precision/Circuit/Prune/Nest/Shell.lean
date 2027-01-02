module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest.Tame
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Make the unused inner part and the outer buffer of a magnetic band explicit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest

open QFTInfra.Foundation (Point)
open QFTInfra.CFT (inversion)
open Network.Diagram (radius_triangle radius_distance_comm)
open Stress.Geometry (radius_smul radius_pos)
open Critical (Spacing)
open scoped Classical

local notation "ρ" => QFTInfra.Foundation.radius (d := 2)

variable {x y z u v : Point 2} {r R t : ℝ} {f : Point 2 → Point 2} {k : Point 2 → ℝ}


structure Ring where
  pos : Point 2
  size : ℝ
  live : 0 < size

namespace Ring

variable {a b c : Ring}

def zone (a : Ring) :=
  {z : Point 2 | a.size/8 ≤ ρ (z-a.pos) ∧ ρ (z-a.pos) < a.size}

def hole (a : Ring) := a.size / 10^7

def extent (t : ℝ) (a : Ring) := 10^6 * t^2 * a.size

def shell (t : ℝ) (a : Ring) : Set Network.Volume.Space :=
  {w | a.hole ≤ dist w (Network.Volume.center a.pos) ∧ dist w (Network.Volume.center a.pos) ≤ a.extent t}

def Below (t : ℝ) (a b : Ring) := ρ (a.pos-b.pos) + a.extent t ≤ b.hole

def Apart (t : ℝ) (a b : Ring) := a.extent t + b.extent t ≤ ρ (a.pos-b.pos)

theorem hole_pos (a : Ring) : 0 < a.hole := div_pos a.live (by positivity)

theorem extent_large (ht : 1 ≤ t) (a : Ring) : 10^6*a.size ≤ a.extent t := by
  rw [extent,mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left a.live.le (one_le_pow₀ ht)) (by positivity)

theorem extent_pos (ht : 1 ≤ t) (a : Ring) : 0 < a.extent t :=
  (mul_pos (by positivity) a.live).trans_le (extent_large ht _)

theorem radius_order (ht : 1 ≤ t) (a : Ring) : a.hole < a.extent t := by
  unfold hole
  exact lt_of_lt_of_le (by linarith only [a.live] : a.size / 10^7 < 10^6 * a.size)
    (extent_large ht _)

theorem Apart.symm (h : a.Apart t b) : b.Apart t a := by
  rwa [Apart,add_comm,radius_distance_comm]

theorem Below.size (h : a.Below t b) (ht : 1 ≤ t) : 2*a.size < b.size := by
  rw [Below,hole] at h
  linarith only [a.live,h,radius_nn (a.pos-b.pos),extent_large ht a]

theorem Below.subset (h : a.Below t b) (ht : 1 ≤ t) :
    patch a.pos a.size ⊆ patch b.pos b.size := by
  intro z hz
  change ρ (z-a.pos) ≤ 2*a.size at hz
  change ρ (z-b.pos) ≤ 2*b.size
  rw [Below,hole] at h
  linarith only [radius_triangle z a.pos b.pos,h,hz,extent_large ht a,a.live,b.live]

theorem Below.trans (h : a.Below t b) (g : b.Below t c) (ht : 1 ≤ t) :
    a.Below t c := by
  unfold Below at *
  linarith only [radius_triangle a.pos b.pos c.pos,h,g,radius_order ht b]

theorem zone_subset (a : Ring) : a.zone ⊆ patch a.pos a.size :=
  fun _ hz => hz.2.le.trans (by linarith only [a.live] : a.size ≤ 2*a.size)

end Ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest
end

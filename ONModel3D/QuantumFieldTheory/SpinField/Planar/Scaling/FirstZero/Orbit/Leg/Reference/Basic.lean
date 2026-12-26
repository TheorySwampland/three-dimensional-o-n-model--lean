module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Result.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Reference.Basic

/-! The second assignment vanishes by imbalance. The remaining
one-leg response keeps the factor one half of the folded word. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg

open Collision QFTInfra.Foundation
open Return (Tail)
open Pole (base)
open Collision.Ring (factor)

variable {ν : State} {z : UnitFn} {Δ : ℝ}

theorem response_one_at (U : Tail) (h : SeparatedBound ν z) (Γ : Ring.Gauge)
    (B : ℝ) (A D : List (Point 2)) (y : Point 2) :
    responseAt U ν z Γ B A D [] [y] = joint U ν z A (D ++ [y]) / (2 * Γ.rate B) := by
  have hz : joint U ν z [] [y] = 0 := joint_unbalanced_sep U h (by simp) (by simp)
  have hb := Odd.blend_replicate (joint U ν z) A D [] [] y y 0 1
  norm_num [Odd.repeated, Finset.sum_range_succ, hz, joint_vacuum_sep U h] at hb
  rw [responseAt, hb, Odd.normalAt, List.length_singleton, pow_one]
  ring

theorem packet_one_at (U : Tail) (h : SeparatedBound ν z) (Γ : Ring.Gauge) (y v : Point 2) :
    packetAt U ν z Γ (1/2) [] [y] v = baseAt Γ * legAt U ν z Γ y v := by
  rw [packetAt, response_one_at U h Γ, baseAt, legAt, List.cons_append, List.nil_append]
  ring

theorem response_one (U : Tail) (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    (B : ℝ) (A D : List (Point 2)) (y : Point 2) :
    response U ν z Δ B A D [] [y] = joint U ν z A (D ++ [y]) / (2 * factor Δ B) := by
  have _ := hg
  exact response_one_at U h.separated (Ring.homogeneous Δ) B A D y

theorem packet_one (U : Tail) (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ)) (y v : Point 2) :
    packet U ν z Δ (1/2) [] [y] v = base Δ * leg U ν z Δ y v := by
  have _ := hg
  exact packet_one_at U h.separated (Ring.homogeneous Δ) y v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg

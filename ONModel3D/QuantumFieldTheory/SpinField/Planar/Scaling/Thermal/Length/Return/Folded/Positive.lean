module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Free.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Folded.Definition

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Degree.Positive
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Positive.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Avg.Basic

/-! For the sum of four assignments only the symmetric observed pair is needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Folded

open Collision NonGaussian QFTInfra.Foundation
open Collision.Replica
open Collision.Degree (tagged four channel_eq avg_sum_nonneg folded)
open Collision.Cloud (Stage points spot)
open Collision.Ring (Stack spinUnit spinUnit_pos)
open Collision.Odd (avg avg_add)
open Collision.Evolution (channel)
open Collision.Replica.Free (Dose Legs observed_true_pair)

variable {ν : State}

private theorem fixed_nonneg (hν : Active ν)
    (z : UnitFn) (S : Stack) (n : ℕ) (P N : List Site) (p q : Site) :
    0 ≤ avg P N (four ν z S n p q) := by
  let w := Layer.total (S.field z n) Finset.univ
  let C := spinUnit z n ^ (P.length + 1 + 1 + N.length) /
    Layer.vacuum ν (S.field z n) Finset.univ / 2^(P.length + N.length)
  have hC : 0 ≤ C := div_nonneg (div_nonneg (pow_pos (spinUnit_pos z n) _).le
    (Layer.vacuum_pos ν _ _).le) (by positivity)
  have he (b c : Bool) : avg P N (tagged ν z S n p q b c) =
      C * Collision.Odd.Positive.pair ν w P N p q b c := by
    simp only [avg, tagged, Stack.read, Ring.scaled, Layer.read, C, Collision.Odd.Positive.pair, w,
      List.length_cons, Probe.assign_length, ← Finset.sum_div, ← Finset.mul_sum]
    ring
  have hp := Return.Odd.Free.observed_nonneg hν w
    ((true,p)::(true,q)::P.map (Prod.mk true)) (N.map (Prod.mk true))
  rw [observed_true_pair] at hp
  simp only [Fintype.sum_bool] at hp
  unfold four
  rw [avg_add,avg_add,avg_add,he,he,he,he,← mul_add,← mul_add,← mul_add]
  apply mul_nonneg hC
  unfold Collision.Odd.Positive.pair
  linarith only [hp]

theorem positive_at (hν : Active ν) (z : UnitFn) (S : Stack) (a : Stage)
    (P N : List (Point 2)) :
    0 ≤ folded ν z S a P N (1,1) := by
  have hpos (X : List (Point 2)) : Cloud.Pos (points X a) := by
    intro u hu
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hu
    exact (Cloud.cube_prob a.2 x a.1).1
  have hx : 0 ≤ spot 0 a := (Cloud.cube_prob a.2 0 a.1).1
  refine Cloud.sample_nonneg (hpos P) fun p _ => Cloud.sample_nonneg (hpos N) fun q _ => ?_
  rw [show channel ν z S false 0 (1,1) a = _ from funext fun U => funext fun V =>
    channel_eq ν z S a U V]
  exact avg_sum_nonneg p q hx
    (fun i U V => Cloud.sum (spot 0 a) fun j => four ν z S a.2 i j U V)
    fun i => avg_sum_nonneg p q hx (four ν z S a.2 i) (fixed_nonneg hν z S a.2 p q i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Folded

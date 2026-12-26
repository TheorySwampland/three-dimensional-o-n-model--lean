module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Degree.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Positive.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Avg.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Passage.Exchange
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear.Basic

/-! Sum all four allocations of the two central labels at fixed sites.
The signed-field pair inequality applies after summing the exterior
assignments. Sampling both central sites from the same window makes
the two mixed allocations equal in the average. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Degree

open NonGaussian QFTInfra.Foundation Replica
open Cloud (Stage points spot)
open Collision.Ring (Stack spinUnit spinUnit_pos)
open Collision.Odd (avg avg_add)
open Collision.Evolution (channel)
open Free (Dose Legs)

variable {ν : State} {z : UnitFn} {Δ : ℝ}

private def tagged (ν : State) (z : UnitFn) (S : Stack) (n : ℕ)
    (p q : Site) (b c : Bool) (U V : Legs) :=
  S.read ν z n ((b,p) :: (c,q) :: U) V

private def four (ν : State) (z : UnitFn) (S : Stack) (n : ℕ) (p q : Site) (U V : Legs) :=
  tagged ν z S n p q true true U V + tagged ν z S n p q false false U V +
    (tagged ν z S n p q true false U V + tagged ν z S n p q false true U V)

private theorem fixed_nonneg (hν : IsFreeBoundaryState betaChi ν)
    (z : UnitFn) (S : Stack) (n : ℕ) (P N : List Site) (p q : Site) :
    0 ≤ avg P N (four ν z S n p q) := by
  let w := Layer.total (S.field z n) Finset.univ
  let C := spinUnit z n ^ (P.length + 1 + 1 + N.length) /
    Layer.vacuum ν (S.field z n) Finset.univ / 2^(P.length + N.length)
  have hC : 0 ≤ C := div_nonneg (div_nonneg (pow_pos (spinUnit_pos z n) _).le
    (Layer.vacuum_pos ν _ _).le) (by positivity)
  have he (b c : Bool) : avg P N (tagged ν z S n p q b c) =
      C * Odd.Positive.pair ν w P N p q b c := by
    simp only [avg, tagged, Stack.read, Ring.scaled, Layer.read, C, Odd.Positive.pair, w,
      List.length_cons, Probe.assign_length, ← Finset.sum_div, ← Finset.mul_sum]
    ring
  have hp := (abs_le.mp (Odd.Positive.bound hν w P N p q)).1
  unfold four
  rw [avg_add, avg_add, avg_add, he, he, he, he, ← mul_add, ← mul_add, ← mul_add]
  exact mul_nonneg hC (by linarith only [hp])

private theorem channel_eq (ν : State) (z : UnitFn) (S : Stack) (a : Stage) (U V : Legs) :
    channel ν z S false 0 (1,1) a U V =
      Cloud.sum (spot 0 a) (fun p => Cloud.sum (spot 0 a) (fun q => four ν z S a.2 p q U V)) := by
  let x := spot 0 a
  let F (b c : Bool) := Cloud.sum x fun p => Cloud.sum x fun q => tagged ν z S a.2 p q b c U V
  have hm : F false true = F true false := by
    unfold F
    rw [Cloud.sum_comm x x (fun p q => tagged ν z S a.2 p q false true U V)]
    refine congrArg (Cloud.sum x) (funext fun p => congrArg (Cloud.sum x) (funext fun q => ?_))
    exact Ring.scaled_perm ν z a.2 (S.field z a.2) Finset.univ
      (List.Perm.swap (true,p) (false,q) U) (List.Perm.refl V)
  have he : channel ν z S false 0 (1,1) a U V = F true true + F false false + 2 * F true false := by
    simp only [channel, Evolution.combine, Evolution.weight, Bool.false_eq_true, ↓reduceIte,
      one_mul, mul_one, Evolution.read, Evolution.test_power]
    rfl
  rw [he, two_mul]
  simp only [four, Cloud.sum_add_fun]
  change _ = F true true + F false false + (F true false + F false true)
  rw [hm]

private theorem avg_sum_nonneg (P N : List Site) {x : Dose} (hx : 0 ≤ x)
    (F : Site → Legs → Legs → ℝ) (hf : ∀ p, 0 ≤ avg P N (F p)) :
    0 ≤ avg P N (fun U V => Cloud.sum x (fun p => F p U V)) := by
  unfold Cloud.sum
  rw [Odd.avg_sum P N _ (fun p U V => x p * F p U V)]
  refine Finset.sum_nonneg fun p _ => ?_
  rw [Odd.avg_const_mul]
  exact mul_nonneg (hx p) (hf p)

theorem positive_at (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (S : Stack) (a : Stage)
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

theorem positive (h : Regular ν z Δ) (S : Stack) (a : Stage) (P N : List (Point 2)) :
    0 ≤ folded ν z S a P N (1,1) :=
  positive_at h.free z S a P N

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Degree
end

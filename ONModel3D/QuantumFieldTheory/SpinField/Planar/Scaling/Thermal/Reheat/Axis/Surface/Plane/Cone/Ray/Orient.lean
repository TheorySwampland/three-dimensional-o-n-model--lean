module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Normal.Spread
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Ray.Orient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two orientations of a transverse displacement satisfy the
same high-difference estimate on the full band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Ray

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Recovery.Plane.Cone (spread_power)
open Recovery.Plane.Cone.Ray (star_contraction reverse_bound unitary_sq_left)

variable (β : Band)

def turn (i : Fin 2) (positive : Bool) : Whole β →L[ℂ] Whole β :=
  if positive then Cone.U β i ^ 2 else star (Cone.U β i ^ 2)

theorem turn_norm (i : Fin 2) (positive : Bool) : ‖turn β i positive‖ ≤ 1 := by
  cases positive
  · exact star_contraction (Cone.U_sq_norm β i)
  · exact Cone.U_sq_norm β i

private theorem turn_forward (i : Fin 2) (positive : Bool) : Commute (turn β i positive) (forward β) := by
  have hc := (Cone.forward_commute β i).symm.pow_left 2
  cases positive
  · simpa only [turn, Bool.false_eq_true, ↓reduceIte, (Cone.forward_self β).star_eq] using hc.star_star
  · exact hc

theorem turn_step (i : Fin 2) (positive : Bool) : Commute (turn β i positive) (Surface.Plane.step β) :=
  (turn_forward β i positive).mul_right (turn_forward β i positive)

theorem turn_bound (i : Fin 2) (positive : Bool) (L : ℕ) (hL : 0 < L) :
    ‖(1 - turn β i positive) * (forward β)^(2*(8*L))‖ ≤ 8192 / ((L:ℝ)+1) := by
  cases positive
  · exact (reverse_bound (P := (forward β)^(2*(8*L))) (Cone.U_sq_norm β i)
      (unitary_sq_left (Cone.unitary_left β i) (Cone.unitary_right β i))).trans (Cone.bound β i L hL)
  · exact Cone.bound β i L hL

theorem turn_high (i : Fin 2) (positive : Bool) (k m l : ℕ) (hk : 0 < k)
    (hm : 1048576*k*m ≤ 2*l) : ‖(1-(turn β i positive)^k)^m * (Surface.Plane.step β)^l‖ ≤ (1/8:ℝ)^m := by
  let N := 65536*k
  have hN : 0 < N := Nat.mul_pos (by decide) hk
  have hr : (2*(8*N))*m ≤ 2*l := by
    simpa only [N, ← Nat.mul_assoc, Nat.reduceMul] using hm
  have hcoef : (k:ℝ) * (8192 / ((N:ℝ)+1)) ≤ 1/8 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have he : (N:ℝ) = 65536*(k:ℝ) := by simp [N]
    rw [he]
    linarith
  have hb := (mul_le_mul_of_nonneg_left (turn_bound β i positive N hN) (Nat.cast_nonneg k)).trans hcoef
  have hpow : (Surface.Plane.step β)^l = (forward β)^(2*l) := by
    simpa only [pow_two, Surface.Plane.step] using (pow_mul (forward β) 2 l).symm
  rw [hpow]
  exact (spread_power (turn_norm β i positive) (forward_norm β) (turn_forward β i positive) k
    (2*(8*N)) m (2*l) hr).trans (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg k) (norm_nonneg _)) hb m)
theorem move_bound (i : Fin 2) (b : Bool) (k l : ℕ) (hl : 8 ≤ l) :
    ‖(1-(turn β i b)^k) * (Surface.Plane.step β)^l‖ ≤ 65536 * (k:ℝ) / (l:ℝ) := by
  let N := l/8
  have hN : 0 < N := Nat.div_pos hl (by decide)
  have hn : 8*N*1 ≤ l := by
    simpa only [Nat.mul_one,N,Nat.mul_comm 8] using Nat.div_mul_le_self l 8
  have hlpos : (0:ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hden : (l:ℝ) ≤ 8*((N:ℝ)+1) := by
    exact_mod_cast (Nat.lt_mul_div_succ l (by decide : 0 < (8:ℕ))).le
  have hfrac : (8192:ℝ)/((N:ℝ)+1) ≤ 65536/(l:ℝ) := by
    apply (div_le_div_iff₀ (by positivity) hlpos).mpr
    linarith only [hden]
  have hpow : (Surface.Plane.step β)^(8*N) = (forward β)^(2*(8*N)) := by
    simpa only [pow_two,Surface.Plane.step] using (pow_mul (forward β) 2 (8*N)).symm
  have hspread := spread_power (turn_norm β i b) (Surface.Plane.step_norm β) (turn_step β i b)
    k (8*N) 1 l hn
  simp only [pow_one,hpow] at hspread
  refine hspread.trans ?_
  exact (mul_le_mul_of_nonneg_left ((turn_bound β i b N hN).trans hfrac)
    (Nat.cast_nonneg k)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Ray
end

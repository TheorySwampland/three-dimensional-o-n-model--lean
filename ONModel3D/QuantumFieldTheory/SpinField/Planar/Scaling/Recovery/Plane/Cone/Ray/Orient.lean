module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Normal.Spread
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The spatial bound applies in either orientation. Sufficient time
between successive differences then gives geometric decay in their order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Ray

open MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Light.Plane (Whole forward forward_norm)

private theorem star_contraction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {V : E →L[ℂ] E} (hv : ‖V‖ ≤ 1) : ‖star V‖ ≤ 1 :=
  (norm_star V).trans_le hv

private theorem unitary_sq_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {V : E →L[ℂ] E} (hl : star V * V = 1) (hr : V * star V = 1) :
    star (V^2) * V^2 = 1 := by
  have hc : Commute (star V) V := hl.trans hr.symm
  rw [star_pow, ← hc.mul_pow, hl, one_pow]

private theorem reverse_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {V P : E →L[ℂ] E} (hv : ‖V‖ ≤ 1) (hl : star V * V = 1) :
    ‖(1 - star V) * P‖ ≤ ‖(1 - V) * P‖ := by
  have he : 1 - star V = -star V * (1-V) := by
    rw [neg_mul, mul_sub, mul_one, hl, neg_sub]
  rw [he, mul_assoc]
  refine (norm_mul_le _ _).trans ?_
  rw [norm_neg, norm_star]
  exact mul_le_of_le_one_left (norm_nonneg _) hv

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)

def turn (i : Fin 2) (positive : Bool) : Whole ν →L[ℂ] Whole ν :=
  if positive then Cone.U hν i ^ 2 else star (Cone.U hν i ^ 2)

theorem turn_norm (i : Fin 2) (positive : Bool) : ‖turn hν i positive‖ ≤ 1 := by
  cases positive
  · exact star_contraction (Cone.U_sq_norm hν i)
  · exact Cone.U_sq_norm hν i

private theorem turn_forward (i : Fin 2) (positive : Bool) : Commute (turn hν i positive) (forward hν) := by
  have hc := (Cone.forward_commute hν i).symm.pow_left 2
  cases positive
  · simpa only [turn, Bool.false_eq_true, ↓reduceIte, (Cone.forward_self hν).star_eq] using hc.star_star
  · exact hc

theorem turn_step (i : Fin 2) (positive : Bool) : Commute (turn hν i positive) (Light.Plane.step hν) :=
  (turn_forward hν i positive).mul_right (turn_forward hν i positive)

theorem turn_bound (i : Fin 2) (positive : Bool) (L : ℕ) (hL : 0 < L) :
    ‖(1 - turn hν i positive) * (forward hν)^(2*(8*L))‖ ≤ 8192 / ((L:ℝ)+1) := by
  cases positive
  · exact (reverse_bound (P := (forward hν)^(2*(8*L))) (Cone.U_sq_norm hν i)
      (unitary_sq_left (Cone.unitary_left hν i) (Cone.unitary_right hν i))).trans (Cone.bound hν i L hL)
  · exact Cone.bound hν i L hL

theorem turn_high (i : Fin 2) (positive : Bool) (k m l : ℕ) (hk : 0 < k)
    (hm : 1048576*k*m ≤ 2*l) : ‖(1-(turn hν i positive)^k)^m * (Light.Plane.step hν)^l‖ ≤ (1/8:ℝ)^m := by
  let N := 65536*k
  have hN : 0 < N := Nat.mul_pos (by decide) hk
  have hr : (2*(8*N))*m ≤ 2*l := by
    simpa only [N, ← Nat.mul_assoc, Nat.reduceMul] using hm
  have hcoef : (k:ℝ) * (8192 / ((N:ℝ)+1)) ≤ 1/8 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have he : (N:ℝ) = 65536*(k:ℝ) := by simp [N]
    rw [he]
    linarith
  have hb := (mul_le_mul_of_nonneg_left (turn_bound hν i positive N hN) (Nat.cast_nonneg k)).trans hcoef
  have hpow : (Light.Plane.step hν)^l = (forward hν)^(2*l) := by
    simpa only [pow_two, Light.Plane.step] using (pow_mul (forward hν) 2 l).symm
  rw [hpow]
  exact (Cone.spread_power (turn_norm hν i positive) (forward_norm hν) (turn_forward hν i positive) k
    (2*(8*N)) m (2*l) hr).trans (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg k) (norm_nonneg _)) hb m)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Ray
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A centered one-step derivative on a remote plane is approximated
by a secant between two actual planes. The second-difference cost is
paid at an earlier plane, uniformly in the secant length. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source

open Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram Stress.Fixed Stress.Fixed.Construction
open NonGaussian (betaChi)
open Displacement (centralWord central stepCost inBox_bounded centralWord_le differences_le)
open Thermal.Exclusion.Detection.Mixing (borel borel_norm)
open Thermal.Exclusion.Detection.Positive.Cross (Space)
open WallFilter (grad)

private theorem telescope {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (w : ℕ → H) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ k : ℕ, ‖(w k - w (k+1)) - (w (k+1) - w (k+2))‖ ≤ B) (m : ℕ) :
    ‖(m : ℝ) • (w 0 - w 1) - (w 0 - w m)‖ ≤ (m : ℝ)^2 * B := by
  have hstep (k : ℕ) : ‖(w 0 - w 1) - (w k - w (k+1))‖ ≤ (k : ℝ) * B := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← sub_add_sub_cancel (w 0 - w 1) (w k - w (k+1)), Nat.cast_succ,
        add_mul, one_mul]
      exact (norm_add_le _ _).trans (add_le_add ih (h k))
  induction m with
  | zero => simp
  | succ m ih =>
    have he : ((m + 1 : ℕ) : ℝ) • (w 0 - w 1) - (w 0 - w (m+1)) =
        ((m : ℝ) • (w 0 - w 1) - (w 0 - w m)) + ((w 0 - w 1) - (w m - w (m+1))) := by
      rw [Nat.cast_succ, add_smul, one_smul]
      abel
    rw [he]
    refine (norm_add_le _ _).trans ((add_le_add ih (hstep m)).trans ?_)
    rw [Nat.cast_succ]
    linarith only [hB, mul_nonneg (Nat.cast_nonneg m) hB]

variable {X : Observable} {n r m : ℕ} {U R : ℝ}

private theorem second_cost (hr : 0 < r) (hX : IsBoundedObservable X)
    (hs : DependsOn X (box r : Set Site)) (hn : 11 * r ≤ n)
    (hb : Shell.mirror (XY.freeState betaChi) X (9 * r) ≤ U) :
    ‖(borel n X - borel (n+2) X) - (borel (n+2) X - borel (n+4) X)‖ ≤
      4 * ((stepCost / r) ^ 2 * U) := by
  have hν := NonGaussian.Threshold.free_at_chi
  have hi := inBox_bounded (XY.freeState betaChi) hX hs
  have hc {Y : Observable} (hy : IsBoundedObservable Y) : IsBoundedObservable (central 2 Y) :=
    ((hy.translate _).sub (hy.translate _)).smul _
  have hh := (hi.centralWord hν [2,2]).dependsOn
  have ha : IsBoundedObservable (centralWord [2,2] X) := hc (hc hX)
  rw [borel_second hX, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
    borel_norm ha hh (by norm_num; omega)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (centralWord_le hν hi [2,2] (by norm_num; omega)).trans
    ((differences_le hν hi [2,2] (h := 9*r) (s := n+2) (by omega) hr (by norm_num; omega)).trans
      (mul_le_mul_of_nonneg_left hb (sq_nonneg _)))

theorem axis_secant (hr : 0 < r) (hX : IsBoundedObservable X)
    (hs : DependsOn X (box r : Set Site)) (hn : 11 * r ≤ n) (hU : 0 ≤ U)
    (hb : Shell.mirror (XY.freeState betaChi) X (9 * r) ≤ U)
    (hR : 0 ≤ R) (hm : 0 < m) :
    dist (borel (n + 1) (grad R X 2))
      ((R / (2 * m)) • (borel n X - borel (n + 2 * m) X)) ≤
      R * (2 * m) / (r : ℝ) ^ 2 * (stepCost ^ 2 * U) := by
  let w (k : ℕ) := borel (n + 2 * k) X
  have hw (k : ℕ) : ‖(w k - w (k+1)) - (w (k+1) - w (k+2))‖ ≤
      4 * ((stepCost / r) ^ 2 * U) := by
    simp only [w, Nat.mul_add, Nat.mul_one, ← Nat.add_assoc]
    exact second_cost hr hX hs (by omega) hb
  have ht := telescope w (by positivity : 0 ≤ 4 * ((stepCost / r) ^ 2 * U)) hw m
  have he : borel (n + 1) (grad R X 2) - (R / (2 * m)) • (borel n X - borel (n + 2 * m) X) =
      (R / (2 * m)) • ((m : ℝ) • (w 0 - w 1) - (w 0 - w m)) := by
    rw [borel_axis hX, smul_sub (R / (2 * m)) ((m : ℝ) • _), smul_smul,
      show R / (2 * m) * m = R / 2 by field_simp]
    simp [w]
  rw [dist_eq_norm, he, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ R / (2 * m))]
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq ?_
  field_simp
  norm_num

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source

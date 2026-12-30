module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Shift.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Borel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! The error between a central derivative and a horizontal secant is
controlled by a second difference at a single plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Shift

open Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram Stress.Fixed Stress.Fixed.Construction
open NonGaussian (betaChi)
open Displacement (step stepCost differences differences_le inBox_bounded)
open Thermal.Exclusion.Detection.Mixing (borel borel_norm)
open Thermal.Exclusion.Wall.Separation.Patch.Analytic (borel_sub)
open QFTInfra.LatticeMaximalCorrelation (incr shift_shift shift_zero shift_sub)
open QFTInfra.LatticeMaximalCorrelation renaming shift → slide

private theorem telescope {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (w : ℕ → H) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ k : ℕ, ‖(w (k+2)-w (k+1)) - (w (k+1)-w k)‖ ≤ B) (m : ℕ) :
    ‖(m : ℝ) • ((1/2:ℝ) • (w 2-w 0)) - (w (m+1)-w 1)‖ ≤ (m:ℝ)^2 * B := by
  let v := (1/2:ℝ) • (w 2-w 0)
  have hs (k : ℕ) : ‖v - (w (k+2)-w (k+1))‖ ≤ (2*(k:ℝ)+1)*B := by
    induction k with
    | zero =>
      rw [show v - (w (0+2)-w (0+1)) =
        (-1/2:ℝ) • ((w (0+2)-w (0+1)) - (w (0+1)-w 0)) by unfold v; module,norm_smul]
      rw [Real.norm_eq_abs,abs_of_neg (by norm_num : (-1/2:ℝ)<0),Nat.cast_zero]
      exact (mul_le_mul_of_nonneg_left (h 0) (by norm_num)).trans (by linarith)
    | succ k ih =>
      have he : v - (w (k+1+2)-w (k+1+1)) =
          v - (w (k+2)-w (k+1)) - ((w (k+1+2)-w (k+1+1)) - (w (k+1+1)-w (k+1))) := by
        abel
      rw [he]
      refine (norm_sub_le _ _).trans ((add_le_add ih (h (k+1))).trans ?_)
      rw [Nat.cast_succ]
      linarith
  induction m with
  | zero => simp
  | succ m ih =>
    have he : ((m+1:ℕ):ℝ) • v - (w (m+1+1)-w 1) =
        ((m:ℝ) • v - (w (m+1)-w 1)) + (v - (w (m+2)-w (m+1))) := by
      rw [Nat.cast_succ,add_smul,one_smul]
      abel
    rw [he]
    refine (norm_add_le _ _).trans ((add_le_add ih (hs m)).trans_eq ?_)
    rw [Nat.cast_succ]
    ring

variable {X : Observable} {k : Fin 3} {n m r : ℕ} {R U : ℝ}

private theorem shifted_second (hX : IsBoundedObservable X) (n : ℕ)
    (d : Site) (k : Fin 3) :
    (borel n (slide (d+step k+step k) X) - borel n (slide (d+step k) X)) -
      (borel n (slide (d+step k) X)-borel n (slide d X)) =
      borel n (slide d (differences [k,k] X)) := by
  have hb (v : Site) : IsBoundedObservable (slide v X) := hX.translate _
  simp only [Displacement.differences,incr,shift_sub,shift_shift,← add_assoc,borel_sub (hb _) (hb _),
    borel_sub ((hb _).sub (hb _)) ((hb _).sub (hb _))]

private theorem estimate (hX : IsBoundedObservable X) (hs : DependsOn X (box r : Set Site))
    (hr : 0 < r) (hn : 11*r ≤ n) (hb : Shell.mirror (XY.freeState betaChi) X (9*r) ≤ U)
    (d : Site) (hd : d 2 = 0) (k : Fin 3) :
    ‖borel n (slide d (differences [k,k] X))‖ ≤ (stepCost / r)^2 * U := by
  have hν := NonGaussian.Threshold.free_at_chi
  have hi := inBox_bounded (XY.freeState betaChi) hX hs
  have hc : IsBoundedObservable (incr (step k) X) := (hX.translate _).sub hX
  have he : IsBoundedObservable (differences [k,k] X) := (hc.translate _).sub hc
  rw [borel_shift he _ hd,LinearIsometry.norm_map,
    borel_norm he (hi.differences hν [k,k]).dependsOn (by norm_num; omega)]
  exact (differences_le hν hi [k,k] (h := 9*r) (s := n) (by omega) hr (by norm_num; omega)).trans
    (mul_le_mul_of_nonneg_left hb (sq_nonneg _))

theorem secant (hk : k ≠ 2) (hr : 0 < r) (hX : IsBoundedObservable X)
    (hs : DependsOn X (box r : Set Site)) (hn : 11*r ≤ n) (hU : 0 ≤ U)
    (hb : Shell.mirror (XY.freeState betaChi) X (9*r) ≤ U) (hR : 0 ≤ R) (hm : 0 < m) :
    dist (borel n (grad R X k)) ((R/m) • (borel n (slide (m • step k) X) - borel n X)) ≤
      (R/r) * ((m:ℝ)/r) * (stepCost^2 * U) := by
  let d (a : ℕ) := a • step k - step k
  let w (a : ℕ) := borel n (slide (d a) X)
  have hd (a : ℕ) : d (a+1) = d a + step k := by
    simp only [d,add_nsmul,one_nsmul,add_sub_cancel_right,sub_add_cancel]
  have hw (a : ℕ) : ‖(w (a+2)-w (a+1)) - (w (a+1)-w a)‖ ≤ (stepCost / r)^2 * U := by
    have ha : d a 2 = 0 := by simp [d,Displacement.step_other hk]
    unfold w
    rw [hd (a+1),hd,shifted_second hX]
    exact estimate hX hs hr hn hb _ ha k
  have ht := telescope w (by positivity : 0 ≤ (stepCost / r)^2 * U) hw m
  have hu : w 2 = borel n (slide (step k) X) := by simp only [w,d,two_nsmul,add_sub_cancel_right]
  have hv : w 0 = borel n (slide (-step k) X) := by simp [w,d]
  have hw₁ : w 1 = borel n X := by simp [w,d,shift_zero]
  have hm₁ : w (m+1) = borel n (slide (m • step k) X) := by simp only [w,d,add_nsmul,one_nsmul,add_sub_cancel_right]
  have he : borel n (grad R X k) - (R/m) • (borel n (slide (m • step k) X) - borel n X) =
      (R/m) • ((m:ℝ) • ((1/2:ℝ) • (w 2-w 0)) - (w (m+1)-w 1)) := by
    rw [borel_grad hX,hu,hv,hm₁,hw₁,smul_sub (R/m) ((m:ℝ) • _),smul_smul,smul_smul,
      show R/m*m*(1/2) = R/2 by field_simp]
  rw [dist_eq_norm,he,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ R / m)]
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq ?_
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Shift
end

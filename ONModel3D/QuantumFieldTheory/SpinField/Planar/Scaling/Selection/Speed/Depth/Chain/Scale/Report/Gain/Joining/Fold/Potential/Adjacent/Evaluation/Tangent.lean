module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Evaluation.Model
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Derivative
import Mathlib.Tactic.Positivity

/-! Read the derivative of the measured forward map, including the zeroth order, from the same reset polynomial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent.Evaluation

open Finset PowerSeries WordJet
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Ancestor.Marginal.Grade (linked agrees basis mono span)
open Actual.Overlap.Interpolation (whole)
open Actual.Update.Power (extract weight_power)
open scoped Classical

variable {N m n d k h : ℕ} {F G : Direction} {f g : ℝ → ℝ}

open Actual.Ancestor
open Selection.Path (origin)
open Selection.Path.Series (origin_comp)
open Lag (replace)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T : FormalMultilinearSeries ℝ E E} {x : E} {u v : E → Direction}

def velocity (T : FormalMultilinearSeries ℝ E E) (n : ℕ) (x ξ : E) (t : ℝ) :=
  ∑ i : Fin n, t^i.val • T.derivSeries i.val (fun _ => x) ξ

omit [FiniteDimensional ℝ E] in
theorem velocity_eq (T : FormalMultilinearSeries ℝ E E) (n : ℕ) (x ξ : E) (t : ℝ) :
    extract n 1 (fun u => Coordinate.curve n T (x+u • ξ) t) = t • velocity T n x ξ t := by
  have hc : Curve n (fun u => Coordinate.curve n T (x+u • ξ) t) := by
    refine Curve.sum (g := fun i : Fin n => fun u => t^(i.val+1) •
      T (i.val+1) (fun _ => x+u • ξ)) ?_
    exact fun i _ => (Curve.line (Adjacent.diagonal T _) x ξ i.isLt).scale _
  apply hc.derivative.unique
  rw [velocity,smul_sum]
  unfold Coordinate.curve
  refine HasDerivAt.fun_sum fun i _ => ?_
  have hf := (Lag.differentiate T i.val x).comp_hasDerivAt_of_eq 0 (Adjacent.ray x ξ) (by simp)
  rw [smul_smul,← pow_succ']
  exact hf.const_smul _

omit [FiniteDimensional ℝ E] in
theorem velocity_scale (T : FormalMultilinearSeries ℝ E E) (n : ℕ)
    (x ξ : E) (t c : ℝ) :
    velocity T n (c • x) ξ t = velocity T n x ξ (t*c) := by
  refine sum_congr rfl fun i _ => ?_
  rw [(T.derivSeries i.val).map_smul_univ (fun _ => c) (fun _ => x)]
  simp only [prod_const,card_univ,Fintype.card_fin,_root_.smul_apply,smul_smul,mul_pow]

open Module
variable {I : Type} [Fintype I] (B : Basis I ℝ E)

omit [Fintype I] in
theorem component (T : FormalMultilinearSeries ℝ E E) (x ξ : E) (b : I) (hk : k < n) :
    Fits k (n^2) (Word.Profile.ray (Lag.component B T b ξ) x)
      (fun t => B.repr (velocity T n x ξ t) b) := by
  let F := Word.Profile.ray (Lag.component B T b ξ) x
  have hb (i : Fin n) : i.val ≤ n^2 := i.isLt.le.trans (by rw [sq]; exact Nat.le_mul_self n)
  have h (i : Fin n) := (Fits.power k (hb i)).scale (coeff i.val F)
  refine (Fits.sum (T := univ) (V := fun i : Fin n => coeff i.val F • X^i.val)
    (u := fun i t => coeff i.val F • t^i.val) (fun i _ => h i)).congr ?_ ?_
  · intro j hj
    let a : Fin n := ⟨j,lt_of_le_of_lt hj hk⟩
    rw [map_sum,sum_eq_single_of_mem a (mem_univ _)]
    · rw [map_smul,coeff_X_pow,ite_eq_left (show j = a.val from rfl),smul_eq_mul,mul_one]
    intro i _ hi
    rw [map_smul,coeff_X_pow,ite_eq_right (show j ≠ i.val from fun e => hi (Fin.ext e.symm)),
      smul_zero]
  intro t
  rw [velocity,map_sum,Finset.sum_apply']
  exact sum_congr rfl fun i _ => by
    unfold F
    rw [Lag.component_coeff,map_smul,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent.Evaluation
end

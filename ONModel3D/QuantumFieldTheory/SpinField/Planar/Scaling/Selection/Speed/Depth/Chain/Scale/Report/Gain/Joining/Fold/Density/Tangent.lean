module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Panel
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! Differentiate graded scalar readings one coefficient higher. Multiplication by the series indeterminate restores the usual product rule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density

open Finset PowerSeries WordJet Arm
open scoped Classical

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {p q : X → Direction} {ι : Type} {s : Finset ι} {f : ι → X → Direction}

def tangent (p : X → Direction) (x y : X) : Direction :=
  mk fun n => fderiv ℝ (fun z => coeff (n+1) (p z)) x y

omit [FiniteDimensional ℝ X] in
theorem tangent_coeff (p : X → Direction) (n : ℕ) (x y : X) :
    coeff n (tangent p x y) = fderiv ℝ (fun z => coeff (n+1) (p z)) x y :=
  coeff_mk _ _

theorem tangent_rep (hp : Graded p) (n : ℕ) (x y : X) :
    coeff n (tangent p x y) = (represent p).derivSeries n (fun _ => x) y := by
  have he : (fun z => coeff (n+1) (p z)) = fun z => represent p (n+1) (fun _ => z) :=
    funext fun z => (hp.diagonal _ z).symm
  rw [tangent_coeff,he,(Lag.differentiate _ n x).fderiv]

theorem tangent_graded (hp : Graded p) (y : X) : Graded (fun x => tangent p x y) := by
  intro n
  let L := ContinuousLinearMap.apply ℝ ℝ y
  refine ⟨L.compContinuousMultilinearMap ((represent p).derivSeries n),fun x => ?_⟩
  exact (tangent_rep hp n x y).symm

omit [FiniteDimensional ℝ X] in
theorem tangent_const (a : Direction) (x y : X) :
    tangent (fun _ => a) x y = 0 := by
  ext n
  rw [tangent_coeff,fderiv_const_apply]
  simp

theorem tangent_line (hp : Graded p) (x y : X) (n : ℕ) :
    HasDerivAt (fun t : ℝ => coeff n (p (x+t • y)))
      (coeff n (PowerSeries.X * tangent p x y)) 0 := by
  cases n with
  | zero =>
    rw [coeff_zero_X_mul]
    simp only [coeff_zero_eq_constantCoeff_apply,hp.fixed]
    exact hasDerivAt_const (0:ℝ) (constantCoeff (p 0))
  | succ n =>
    have he : HasDerivAt (fun t : ℝ => x+t • y) y 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const y).const_add x
    rw [coeff_succ_X_mul,tangent_rep hp]
    simpa only [Function.comp_def,zero_smul,add_zero,hp.diagonal] using
      (Lag.differentiate (represent p) n (x+(0:ℝ) • y)).comp_hasDerivAt 0 he

theorem tangent_add (hp : Graded p) (hq : Graded q) (x y : X) :
    tangent (fun z => p z + q z) x y = tangent p x y + tangent q x y := by
  ext n
  have h := (tangent_line (hp.add hq) x y (n+1)).unique
    (by simpa only [map_add] using! (tangent_line hp x y (n+1)).add (tangent_line hq x y (n+1))
      : HasDerivAt _ (coeff (n+1) (PowerSeries.X * tangent p x y) +
        coeff (n+1) (PowerSeries.X * tangent q x y)) _)
  simpa only [coeff_succ_X_mul,map_add] using h

theorem tangent_mul (hp : Graded p) (hq : Graded q) (x y : X) :
    tangent (fun z => p z * q z) x y = tangent p x y * q x + p x * tangent q x y := by
  ext n
  let dp := PowerSeries.X * tangent p x y
  let dq := PowerSeries.X * tangent q x y
  have hm : HasDerivAt (fun t : ℝ => coeff (n+1) (p (x+t • y) * q (x+t • y)))
      (coeff (n+1) (dp * q x + p x * dq)) 0 := by
    simp only [map_add,coeff_mul,← sum_add_distrib]
    refine HasDerivAt.fun_sum fun i _ => ?_
    simpa only [zero_smul,add_zero] using!
      (tangent_line hp x y i.1).mul (tangent_line hq x y i.2)
  have h := (tangent_line (hp.mul hq) x y (n+1)).unique hm
  rw [show dp * q x + p x * dq = PowerSeries.X *
    (tangent p x y * q x + p x * tangent q x y) by unfold dp dq; ring,
      coeff_succ_X_mul,coeff_succ_X_mul] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density
end

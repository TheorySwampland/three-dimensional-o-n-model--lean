module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Backward.Tilt
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Backward.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Lift
import Mathlib.Tactic.Ring

/-! The variation of the full fine-box exponent is the extensive sum of the actual column, indexed one order earlier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Backward

open Finset Reference PowerSeries WordJet
open Actual Actual.Ancestor
open Actual.Update.Power (Pair extensive)
open Actual.Ancestor.Marginal (energySeries energy_zero energy_succ)
open Actual.Ancestor.Marginal.Grade (mean quotient)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine le_combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Potential.Posterior (projection crop tableAt channel background)
open scoped Classical

variable {A : Type} {m s n N : ℕ}
    (a b : ℕ → Pair A s)

def total (b : ℕ → Pair A s) (M : ℕ) (x : Word A M) : Direction :=
  PowerSeries.mk fun n => extensive A M (b n).1 x

theorem shift (M : ℕ) (x : Word A M) :
    energySeries (fun i => (b i).1) M x = X * total b M x := by
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_X_mul,coeff_zero_eq_constantCoeff_apply,energy_zero]
  | succ n =>
    rw [energy_succ,coeff_succ_X_mul,total,coeff_mk]
    rfl

theorem mixed (M : ℕ) (x : Word A M) (t : ℝ) :
    energySeries (fun i => (mix a b t i).1) M x =
      energySeries (fun i => (a i).1) M x + t • energySeries (fun i => (b i).1) M x := by
  ext n
  rw [map_add,map_smul]
  cases n with
  | zero => simp only [coeff_zero_eq_constantCoeff_apply,energy_zero,smul_zero,add_zero]
  | succ n =>
    rw [energy_succ,energy_succ,energy_succ]
    change extensive A M ((a n).1 + t • (b n).1) x = _
    rw [map_add,map_smul,Pi.add_apply,Pi.smul_apply]
    rfl

theorem quotient_mul {Ω : Type} [Fintype Ω] (p : UniqueCFT.Report.Law Ω)
    (H f : Ω → Direction) (r : Direction) :
    quotient p H (fun x => r * f x) = r * quotient p H f := by
  simp only [quotient,mean,smul_eq_C_mul]
  rw [← mul_assoc r _ _]
  rw [mul_sum]
  refine congrArg (· * _) (sum_congr rfl fun _ _ => ?_)
  ring

theorem covariance_rate {Ω : Type} [Fintype Ω] (p : UniqueCFT.Report.Law Ω)
    {H V : Ω → Direction} (hH : ∀ x, constantCoeff (H x) = 0) (f : Ω → Direction) :
    Rate (fun t : ℝ => quotient p (fun x => H x + t • (X * V x)) f)
      (X * (quotient p H (V*f) - quotient p H f * quotient p H V)) := by
  have hv (x) : constantCoeff (X * V x) = 0 := by rw [map_mul,constantCoeff_X,zero_mul]
  have h := quotient_rate p hH hv f
  have he : (fun x => X * V x) * f = fun x => X * (V*f) x := by
    funext x
    rw [Pi.mul_apply,Pi.mul_apply,mul_assoc]
  rw [he,quotient_mul,quotient_mul] at h
  rwa [mul_sub,mul_left_comm X (quotient p H f)]

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {K : Channel (width m) A} {p : Letters A}
    (hc : Meet.Mixing.Interior K) (hp : ∀ S x, 0 < entries p S x)

abbrev kernel (hc : Meet.Mixing.Interior K) (hp : ∀ S x, 0 < entries p S x)
    (a : ℕ → Pair A s) (N : ℕ) :=
  reverseStep (tableAt (m := m) hp N) (channel hc N) (background a m N)

def covariance (hc : Meet.Mixing.Interior K) (hp : ∀ S x, 0 < entries p S x)
    (a : ℕ → Pair A s) (N : ℕ) (v f : Word A (combine N m) → Direction) :=
  kernel hc hp a N (v*f) - kernel hc hp a N f * kernel hc hp a N v

theorem projected (f : Word A (combine N m) → Direction) (z : Word A N) :
    Rate (fun t => kernel hc hp (mix a b t) N f z)
      (X * covariance hc hp a N (total b (combine N m)) f z) := by
  let q := (tableAt (m := m) hp N).posterior (channel hc N) z
  have he (u : ℕ → Pair A s) (g : Word A (combine N m) → Direction) :
      kernel hc hp u N g z = quotient q (energySeries (fun i => (u i).1) (combine N m)) g := by
    simp only [quotient,mean,smul_eq_C_mul]
    rfl
  simp only [covariance,Pi.sub_apply,Pi.mul_apply,he]
  have hm (t : ℝ) : energySeries (fun i => (mix a b t i).1) (combine N m) =
      fun x => energySeries (fun i => (a i).1) (combine N m) x + t • (X * total b (combine N m) x) :=
    funext fun x => (mixed a b _ x t).trans (by rw [shift b])
  simp_rw [hm]
  exact covariance_rate q (energy_zero _ _) f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Backward
end

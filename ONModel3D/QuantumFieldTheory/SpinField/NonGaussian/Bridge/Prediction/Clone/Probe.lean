module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone.Limit

/-! Real directional probes at two physical vertices. A derivative
can delete any remaining clone at that vertex. The two possible
orientations give the real coordinate product with its factor two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone

open Wick
open scoped ComplexConjugate
variable {I L : Type} [DecidableEq I] [DecidableEq L] [Fintype I] [Fintype L]

def direction (π : L → I) (m : ℕ) (a : I) (u : ℂ) (x : L) :=
  u * coefficient π m a x

def zero (f : Terms I) := (f 0 0).re
def one (f : Terms I) (a : I) (u : ℂ) := (u * f 0 (single a)).re
def two (f : Terms I) (a b : I) (u : ℂ) :=
  (conj u * u * f (single a) (single b)).re + (u * u * f 0 (single b + single a)).re

def fluctuation (f : Terms I) (a b : I) (u : ℂ) :=
  zero f * two f a b u - 2 * one f a u * one f b u

variable (π : L → I) {m : ℕ} (J : I → I → ℝ) (h : I → ℂ)

omit [Fintype I] in
theorem front_dir (m : ℕ) (a : I) (u : ℂ) :
    first (fun x => conj (direction π m a u x)) = conj u • front π m a := by
  apply ContinuousLinearMap.ext
  intro z
  funext p
  rw [first_apply,smul_apply,Pi.smul_apply,front,first_apply,smul_eq_mul,diff,diff,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : π x = a <;> simp [direction,coefficient,hx,mul_assoc]

omit [Fintype I] in
theorem back_dir (m : ℕ) (a : I) (u : ℂ) :
    second (direction π m a u) = u • back π m a := by
  apply ContinuousLinearMap.ext
  intro z
  funext p
  simp only [back,second_apply,smul_apply,Pi.smul_apply,smul_eq_mul,diff,direction,
    Finset.mul_sum,mul_assoc]

theorem value_eq (hm : 0 < m) (S : Finset L) :
    value S (table π m J h) =
      normal m (count π S) * zero (sum J h (seed m (count π S))) := by
  rw [value,unmarked π J h hm,read π J h hm]
  simp [zero]

theorem slope_eq (hm : 0 < m) (S : Finset L) (a : I) (u : ℂ) :
    slope S (direction π m a u) (table π m J h) =
      normal m (count π S) * one (sum J h (seed m (count π S))) a u := by
  rw [Wick.slope,value,back_dir,smul_apply,unmarked π J h hm,probe_back π J h hm,zero_add,
    Pi.smul_apply,smul_eq_mul,read π J h hm,mul_left_comm]
  simp [one]

theorem mixed_eq (hm : 0 < m) (S : Finset L) (a b : I) (u : ℂ) :
    mixed S (direction π m a u) (direction π m b u) (table π m J h) =
      normal m (count π S) * two (sum J h (seed m (count π S))) a b u := by
  simp only [mixed,value,front_dir,back_dir,smul_apply,unmarked π J h hm,
    probe_back π J h hm,probe_front π J h hm,zero_add,map_smul,Pi.smul_apply,smul_eq_mul,
    read π J h hm,two,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem covariance_eq (hm : 0 < m) (S : Finset L) (a b : I) (u : ℂ) :
    covariance S (direction π m a u) (direction π m b u) (table π m J h) =
      normal m (count π S)^2 * fluctuation (sum J h (seed m (count π S))) a b u := by
  rw [covariance,value_eq π J h hm,mixed_eq π J h hm,slope_eq π J h hm,slope_eq π J h hm,
    fluctuation]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone
end

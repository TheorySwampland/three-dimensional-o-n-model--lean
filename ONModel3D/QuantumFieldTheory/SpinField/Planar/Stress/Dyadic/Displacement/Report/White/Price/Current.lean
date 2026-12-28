module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Price.Quadratic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Scalar derivatives of a weighted squared posterior reading
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price

open Filter MeasureTheory ProbabilityTheory
open Gaussian (Table law likelihood)
open scoped Topology

variable {I : Type} [Fintype I] {K : Set ℝ} {F G : ℝ → Table I → ℝ} {a b t : ℝ}

/-- Directional derivative of p^d u^2 in the direction (v,k). -/
def current (d p u v k : ℝ) :=
  d * p^(d-1) * v * u^2 + 2 * p^d * u * k

variable {p u v k : ℝ → ℝ} {d x y w l : ℝ}

theorem current_derivative (hp : HasDerivAt p x t) (hu : HasDerivAt u y t)
    (h : 0 < p t) (d : ℝ) :
    HasDerivAt (fun s => p s ^ d * u s ^ 2) (current d (p t) (u t) x y) t := by
  convert (hp.rpow_const (p := d) (.inl h.ne')).fun_mul (hu.fun_pow 2) using 1
  unfold current
  ring

theorem current_sum (d p u : ℝ) (x y b : I → ℝ) :
    current d p u (∑ i, b i * x i) (∑ i, b i * y i) =
      ∑ i, b i * current d p u (x i) (y i) := by
  unfold current
  simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem current_linear (d p u z a v k w l : ℝ) :
    current d p u (z*v-a*w) (z*k-a*l) =
      z * current d p u v k - a * current d p u w l := by
  unfold current
  ring

theorem current_axis (hp : HasDerivAt p (a * v t) t)
    (hu : HasDerivAt u (a * k t) t)
    (hv : HasDerivAt v (a * w) t) (hk : HasDerivAt k (a * l) t)
    (h : 0 < p t) (d : ℝ) :
    HasDerivAt (fun s => current d (p s) (u s) (v s) (k s))
      (a * (current d (p t) (u t) w l +
        2 * (p t ^ d * form d (p t) (u t) (v t) (k t)))) t := by
  have h₁ := (((hp.rpow_const (p := d-1) (.inl h.ne')).const_mul d).fun_mul hv).fun_mul
    (hu.fun_pow 2)
  have h₂ := (((hp.rpow_const (p := d) (.inl h.ne')).const_mul 2).fun_mul hu).fun_mul hk
  convert h₁.fun_add h₂ using 1
  · rfl
  unfold current form
  simp only [Real.rpow_sub_one h.ne']
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price
end

module

public import ONModel3D.StatisticalMechanics.Cylinder.Mehler.Density
public import ONModel3D.StatisticalMechanics.Cylinder.Mehler.Scalar
import Mathlib.Tactic

/-! Symmetry and composition of the Mehler kernel, keeping the bridge density before integration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mehler

open Finset Filter MeasureTheory ProbabilityTheory FixedCenter
open scoped Topology Matrix NNReal Real

variable {I : Type} [Fintype I] {u v t : ℝ}

theorem symmetric (hu : u ∈ Set.Ioo (0 : ℝ) 1) (x y : I → ℝ) : D u x y = D u y x := by
  apply (div_eq_div_iff (pdf_pos one_pos 0 y).ne' (pdf_pos one_pos 0 x).ne').mpr
  simp only [pdf, ← prod_mul_distrib, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  exact prod_congr rfl fun i _ => scalar_symm hu (x i) (y i)

theorem bridge_pdf (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (x y z : I → ℝ) :
    pdf (1 - u ^ 2) (u • x) y * pdf (1 - v ^ 2) (v • z) y * pdf 1 0 z =
      pdf (1 - (u * v) ^ 2) ((u * v) • x) z *
        pdf (bridge u v) (fun i => center u v (x i) (z i)) y * pdf 1 0 y := by
  simp only [pdf, ← prod_mul_distrib, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  exact prod_congr rfl fun i _ => bridge_scalar hu hv (x i) (y i) (z i)

theorem bridge_density (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (x y z : I → ℝ) :
    pdf 1 0 y * (D u x y * D v z y) = D (u * v) x z *
      pdf (bridge u v) (fun i => center u v (x i) (z i)) y := by
  rw [← mul_assoc, pdf_mul_D, D, D, ← mul_div_assoc, div_mul_eq_mul_div,
    div_eq_div_iff (pdf_pos one_pos 0 y).ne' (pdf_pos one_pos 0 z).ne']
  exact bridge_pdf hu hv x y z

theorem compose (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1) (x z : I → ℝ) :
    (∫ y, D u x y * D v z y ∂ν I) = D (u * v) x z := by
  rw [(stationary I).integral]
  simp only [bridge_density hu hv]
  rw [integral_const_mul, pdf_integral (bridge_pos hu hv), mul_one]

theorem center_same (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    center u v x x = slope u v * x := by
  rw [center, slope, div_mul_eq_mul_div,
    div_eq_div_iff (var_pos (mul_mem hu hv)).ne' (add_pos zero_lt_one (mul_mem hu hv).1).ne']
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mehler
end

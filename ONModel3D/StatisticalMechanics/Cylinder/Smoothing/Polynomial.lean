module

public import ONModel3D.StatisticalMechanics.Cylinder.Smoothing.Definition
import Mathlib.Tactic

/-! The translates of a fixed polynomial kernel separate into a finite
sum of products of continuous matrix monomials. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Smoothing

open Restriction Character MeasureTheory Finset

variable {N : ℕ+} {n : ℕ}

abbrev Index (N : ℕ+) := Option (Fin N × Fin N)

def coordinate (c : ℝ) (p : Index N) (h : H N) : ℝ :=
  match p with
  | none => c
  | some (i,j) => h.val.val j i

theorem coordinate_continuous (c : ℝ) (p : Index N) : Continuous (coordinate c p) := by
  rcases p with _ | ⟨i,j⟩
  · exact continuous_const
  exact (Degree.continuous_coordinate j i).comp continuous_subtypeVal

theorem raw_product (g h : H N) :
    raw (g⁻¹*h) = ∑ p : Index N, coordinate 1 p g * coordinate N.val p h := by
  rw [Fintype.sum_option, Fintype.sum_prod_type, coordinate, one_mul]
  change _ + Matrix.trace (g.val.val.transpose * h.val.val) = _
  simp [Matrix.trace, Matrix.mul_apply, coordinate]

def monomial (c : ℝ) (p : Fin n → Index N) : C(H N, ℂ) :=
  ⟨fun h => ↑(∏ i, coordinate c (p i) h),
    Complex.continuous_ofReal.comp
      (continuous_finsetProd univ fun i _ => coordinate_continuous c (p i))⟩

def factor (p : Fin n → Index N) : C(H N, ℂ) :=
  (((∫ g : H N, raw g ^ n ∂haar (H N))⁻¹ : ℝ) : ℂ) • monomial N.val p

theorem kernel_product (n : ℕ) (g h : H N) :
    (kernel N n (g⁻¹*h) : ℂ) =
      ∑ p : Fin n → Index N, monomial 1 p g * factor p h := by
  rw [kernel, raw_product, Fintype.sum_pow, mul_sum, Complex.ofReal_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [prod_mul_distrib, mul_left_comm, Complex.ofReal_mul, Complex.ofReal_mul]
  rfl

def space (N : ℕ+) (n : ℕ) : Submodule ℂ C(H N, ℂ) :=
  Submodule.span ℂ (Set.range (monomial (N := N) (n := n) 1))

instance finite_space (N : ℕ+) (n : ℕ) : Module.Finite ℂ (space N n) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

theorem monomial_mem (p : Fin n → Index N) : monomial 1 p ∈ space N n :=
  Submodule.subset_span ⟨p,rfl⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Smoothing
end

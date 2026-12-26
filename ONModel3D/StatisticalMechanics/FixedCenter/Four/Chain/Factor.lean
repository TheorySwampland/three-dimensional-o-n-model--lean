module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain.Join
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Normal.Dot

/-! Separate the complex terminal factor and the real increment factors
in the integrand of the partition function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain

open Finset MeasureTheory PhaseDiagram
open Leaf (Side corner)
open Five.Angular (Flow)
open Large.Plane (tablePartition)
open scoped Classical

variable {V E : Type} {m : ℕ}

open Large.Plane (tableWeight shifted)
open scoped ComplexConjugate

theorem terminal_dot (u v : E → V) (i : Side E) (a R T b : ℝ) (x : Vertex V E m → Circle) :
    ((a * R * T : ℝ) : ℂ) * shifted (χ u v (.inl i)) b x =
      Normal.dot (-b)
        (((R : ℂ) * x (.inl (dst V i))) * ((T : ℂ) * (↑(∏ j : Fin m, x (.inr (i,j))) : ℂ)))
        ((a : ℂ) * x (.inl (src u v i))) := by
  rw [Large.Plane.shifted_eq, terminal_apply, Normal.dot_neg, Normal.dot]
  simp only [div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj, map_mul,
    starRingEnd_self_apply, Complex.conj_ofReal]
  push_cast
  ring

theorem step_zero (u v : E → V) (a : Step E m) (x : Vertex V E m → Circle) :
    shifted (χ u v (.inr a)) 0 x = (XY.re (x (.inr a)) : ℂ) := by
  simp [shifted, step_apply]

variable [Fintype E]

theorem tableWeight_factor (u v : E → V) (k : Side E → ℝ) (c : Step E m → ℝ)
    (t : E → ℝ) (x : Vertex V E m → Circle) :
    tableWeight (χ u v) (strength k c) (bias t) x =
      ∏ i : Side E, Complex.exp ((k i : ℂ) * shifted (χ u v (.inl i)) (shift t i) x) *
        ((∏ j : Fin m, Real.exp (c (i,j) * XY.re (x (.inr (i,j))))) : ℝ) := by
  rw [tableWeight, Fintype.sum_sum_type, Complex.exp_add, prod_mul_distrib, Complex.exp_sum]
  refine congrArg₂ (· * ·) rfl ?_
  rw [Fintype.sum_prod_type, Complex.exp_sum]
  refine prod_congr rfl fun i _ => ?_
  simp only [Complex.exp_sum, strength, bias, Sum.elim_inr, Pi.zero_apply, step_zero,
    Complex.ofReal_prod, Complex.ofReal_exp, Complex.ofReal_mul]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain
end

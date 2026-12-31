module

public import ONModel3D.StatisticalMechanics.Cylinder.Sum.Power
public import ONModel3D.StatisticalMechanics.Cylinder.Characteristic.Tangent
import Mathlib.Tactic

/-! Recover the real test on the transverse plane from its complex
coordinate coefficients. The longitudinal component has zero limiting
power, even for the difference of the two spatial means. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Temporal

open Reading (Full Pair)
open Mehler (Label half)
open Characteristic (tangent tangent_apply)
open scoped ComplexConjugate

variable {N : ℕ+}

private theorem coordinate_dot (x y : Pair N) :
    (∑ i : Fin N, if i = 0 then 0 else (coordinate x i * star (coordinate y i)).re) =
      Reading.flatten x ⬝ᵥ Reading.flatten y := by
  rw [Characteristic.flatten_dot,EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct,star_trivial,star_trivial,
    dotProduct,dotProduct,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (Fin.zero_le i).eq_or_lt with hi | hi
  · subst i
    simp [tangent_apply]
  simp only [ite_eq_right hi.ne',tangent_apply,ite_eq_left hi,coordinate,Complex.star_def,
    Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im]
  ring

def pairValue (r R : ℕ) (k : Label) (x y : Pair N) (i : Fin N) : ℝ :=
  if i = 0 then 0 else
    Mehler.variance (half r k.val) (half R k.val) * (‖coordinate x i‖^2 + ‖coordinate y i‖^2) +
      2 * Mehler.cross (half r k.val) (half R k.val) * (coordinate x i * star (coordinate y i)).re

theorem pairValue_sum (r R : ℕ) (k : Label) (x y : Pair N) :
    ∑ i : Fin N, pairValue r R k x y i = Characteristic.mode r R k x y := by
  rw [Characteristic.mode_eq,← coordinate_dot,← coordinate_dot,← coordinate_dot,
    ← Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = 0
  · simp [pairValue,hi]
  simp only [pairValue,ite_eq_right hi,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

theorem constant_sum (ρ : ℝ) (r R : ℕ) (x : SpinSpace N) :
    (∑ i : Fin N, if i = 0 then 0 else ZeroMode.joint ρ r R * x i ^ 2) =
      ZeroMode.joint ρ r R * ‖tangent x‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (Fin.zero_le i).eq_or_lt with hi | hi
  · subst i
    simp [tangent_apply]
  simp only [ite_eq_right hi.ne',tangent_apply,ite_eq_left hi,Real.norm_eq_abs,sq_abs]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Temporal
end

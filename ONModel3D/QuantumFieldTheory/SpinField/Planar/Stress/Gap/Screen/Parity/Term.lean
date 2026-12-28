module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Parity.Flip

/-!
# Projection of a polynomial by deleting coefficients

A monomial transforms by the parity of the number of legs of the
reflected color. Cancelling the even terms does not change the size
or the monomials of the table.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Construction StatisticalMechanics StatisticalMechanics.PhaseDiagram Stiffness
open NonGaussian MeasureTheory Filter
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X : Observable}
    {r d n : ℕ} {C : ℝ} {P : Poly r}

namespace Parity

private theorem point_flip {N : ℕ+} (a i : Fin N) (x : SpinSpace N) :
    Generator.flip a x i = (if i = a then -1 else 1) * x i := by
  have he := (Generator.flip a).inner_map_map (Generator.axis i) x
  rw [Generator.flip_axis, real_inner_smul_left] at he
  simp [Generator.axis, EuclideanSpace.inner_single_left, Generator.sign] at he
  by_cases h : i = a
  · rw [ite_eq_left h, neg_one_mul]
    simpa only [ite_eq_left h, neg_one_mul, neg_neg] using congrArg Neg.neg he
  rw [ite_eq_right h, one_mul]
  simpa only [ite_eq_right h, one_mul] using he

theorem flip_coordinate (a i : Fin 2) (σ : SpinConfiguration 2) (x : Site) :
    (flip a σ x).val i = (if i = a then -1 else 1) * (σ x).val i :=
  point_flip (N := 2) a i (σ x).val

theorem flip_field (s : Finset Site) (w : Site → ℝ) (a i : Fin 2) (σ : SpinConfiguration 2) :
    Signal.field s w i (flip a σ) =
      (if i = a then -1 else 1) * Signal.field s w i σ := by
  rw [Signal.field, Signal.field, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [flip_coordinate, mul_left_comm]

def count (T : Monomial r) (a : Fin 2) : ℕ :=
  (Finset.univ.filter fun j => T.color j = a).card

theorem flip_term (T : Monomial r) (a : Fin 2) (σ : SpinConfiguration 2) :
    T.eval (flip a σ) = (-1 : ℝ) ^ count T a * T.eval σ := by
  simp only [Monomial.eval, flip_field, Finset.prod_mul_distrib, ← Finset.prod_filter,
    Finset.prod_const, count]

def keep (a : Fin 2) (P : Poly r) : Poly r where
  size := P.size
  term := P.term
  coeff i := if Odd (count (P.term i) a) then P.coeff i else 0

theorem keep_bound (hP : P.Bound ν d C) (a : Fin 2) : (keep a P).Bound ν d C := by
  refine ⟨hP.size, fun i => ?_, hP.term⟩
  change |if Odd (count (P.term i) a) then P.coeff i else 0| ≤ C
  split
  · exact hP.coeff i
  rw [abs_zero]
  exact (abs_nonneg _).trans (hP.coeff i)

theorem keep_eval (a : Fin 2) (P : Poly r) : (keep a P).eval = oddPart a P.eval := by
  funext σ
  simp only [keep, Poly.eval, oddPart, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
    Function.comp_apply, flip_term, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : Odd (count (P.term i) a)
  · rw [ite_eq_left hi, hi.neg_one_pow]
    ring
  rw [ite_eq_right hi, (Nat.not_odd_iff_even.mp hi).neg_one_pow]
  ring

theorem keep_residual (a : Fin 2) (P : Poly r) (i : Fin 3) :
    Flow.J r i - (keep a P).eval = oddPart a (Flow.J r i - P.eval) := by
  rw [keep_eval]
  funext σ
  have he : Flow.J r i (flip a σ) = -Flow.J r i σ := Flow.J_flip r i a σ
  simp only [oddPart, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Function.comp_apply, he]
  ring

theorem keep_odd (P : Poly r) : (keep 1 (keep 0 P)).OddBoth := by
  intro i hi a
  change (if Odd (count (P.term i) 1) then
    (if Odd (count (P.term i) 0) then P.coeff i else 0) else 0) ≠ 0 at hi
  change Odd (count (P.term i) a)
  have h₁ : Odd (count (P.term i) 1) := of_not_not fun h => hi (ite_eq_right h)
  rw [ite_eq_left h₁] at hi
  have h₀ : Odd (count (P.term i) 0) := of_not_not fun h => hi (ite_eq_right h)
  fin_cases a
  · exact h₀
  · exact h₁

end Parity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end

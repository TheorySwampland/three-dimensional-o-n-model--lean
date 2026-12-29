module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Polynomial.Moment
import Mathlib.Tactic.LinearCombination

/-! The quadratic coefficient retains both charge labels and the
relative sign of the second word. This is essential even when the two
words contain coincident sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Finite

open MeasureTheory StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.FixedCenter.Four
open XY (Charge realTest imagTest re)
open Dose.Neutral.Replica

variable {V E I : Type} [Fintype V] [Fintype E] (q : E → Charge V) (B : E → ℝ)

omit [Fintype V] in
theorem angle (r s : Charge V) (x y : V → Circle) :
    re (r x * r y) * re (s y / s x) =
      (together (r*s) (r/s) (x,y) + together (r/s) (r*s) (x,y)) / 2 := by
  have h₁ : (r x * r y) / (s y / s x) = (r x * s x) * (r y / s y) := by
    rw [div_eq_mul_inv,inv_div,div_eq_mul_inv,div_eq_mul_inv]
    ac_rfl
  have h₂ : (r x * r y) * (s y / s x) = (r x / s x) * (r y * s y) := by
    rw [div_eq_mul_inv,div_eq_mul_inv]
    ac_rfl
  have h := XY.real_add_pair (r x * r y) (s y / s x) 1
  simp only [mul_one,h₁,h₂] at h
  rw [together_apply,together_apply]
  change _ = (re (r x * s x * (r y / s y)) + re (r x / s x * (r y * s y))) / 2
  linear_combination -h/2

theorem read_cosine (P Q r : Charge V) :
    moment q B P Q (cross (cosine r) (cosine r)) =
      Compute.entry (XY.fourier q B) P Q r r := by
  change 2 * mean ((Word.law q B).prod (Word.law q B))
    (delta (cosine P) * delta (cosine Q) * cross (cosine r) (cosine r)) = _
  rw [factor,third,first,second,second,Compute.entry]
  ring

variable [Fintype I] (P Q : Charge V) (p : I → Charge V) (a : I → ℝ)

theorem first_order :
    moment q B P Q (plus p a + minus p a) =
      2 * ∑ i, a i * Compute.entry (XY.fourier q B) P Q (p i) (p i) := by
  have hh : plus p a + minus p a =
      (2:ℝ) • ∑ i, a i • cross (cosine (p i)) (cosine (p i)) := by
    ext ⟨x,y⟩
    rw [ContinuousMap.add_apply,linear]
    simp only [ContinuousMap.smul_apply,ContinuousMap.sum_apply,smul_eq_mul,cross,
      ContinuousMap.coe_mk,cosine,mul_assoc]
  rw [hh,map_smul,map_sum,smul_eq_mul]
  simp only [map_smul,smul_eq_mul,read_cosine]

theorem second_order :
    moment q B P Q (plus p a * minus p a) =
      ∑ i, ∑ j, a i*a j * Compute.entry (XY.fourier q B) P Q (p i*p j) (p i/p j) := by
  have hh : plus p a * minus p a =
      ∑ i, ∑ j, (a i*a j) • ((1/2:ℝ) •
        (together (p i*p j) (p i/p j) + together (p i/p j) (p i*p j))) := by
    ext ⟨x,y⟩
    simp only [plus,minus,ContinuousMap.mul_apply,ContinuousMap.coe_mk,Finset.sum_mul_sum,
      ContinuousMap.sum_apply,ContinuousMap.smul_apply,ContinuousMap.add_apply,smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_mul_mul_comm (a i) _ (a j),angle]
    ring
  rw [hh]
  simp only [map_sum,map_smul,map_add,smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [read_swap q B P Q (p i*p j) (p i/p j),read]
  ring

theorem polynomial (hB : 0 ≤ B) (t : ℝ) :
    0 ≤ Compute.entry (XY.fourier q B) P Q 1 1 +
      2*t*(∑ i, a i * Compute.entry (XY.fourier q B) P Q (p i) (p i)) +
      t^2*(∑ i, ∑ j, a i*a j * Compute.entry (XY.fourier q B) P Q (p i*p j) (p i/p j)) := by
  have h : 0 ≤ moment q B P Q (Dose.Neutral.Replica.insert p a t) :=
    mul_nonneg zero_le_two
      (Square.nonneg (q := q) (((square_difference P).mul (square_difference Q)).mul
        (square_insert p a t)) hB)
  have hx : Dose.Neutral.Replica.insert p a t = 1 + t • (plus p a + minus p a) + (t^2) • (plus p a * minus p a) := by
    ext z
    simp only [Dose.Neutral.Replica.insert,ContinuousMap.mul_apply,ContinuousMap.add_apply,
      ContinuousMap.one_apply,ContinuousMap.smul_apply,smul_eq_mul]
    ring
  rw [hx,map_add,map_add,map_smul,map_smul,read_one,first_order,second_order,
    smul_eq_mul,smul_eq_mul] at h
  exact h.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Finite
end

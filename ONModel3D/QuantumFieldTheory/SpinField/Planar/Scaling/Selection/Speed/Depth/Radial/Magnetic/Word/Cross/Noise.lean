module

import Mathlib.Tactic.LinearCombination

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross.Twin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Sample

/-! Adjoining an independent positive noise word to the record
does not change the determinant. Its mass occurs once in each row
and once in the common denominator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross

open WordJet (Direction)
open PowerSeries Finset
open UniqueCFT.Report (Law)
open scoped Classical

variable {Ω B A : Type} [Fintype Ω] [Fintype B] [Fintype A]
    (q : B × Ω → ℝ) (F : B × Ω → Direction) (m H : B × Ω → ℝ)

theorem base_prod (z : B) : base q Prod.fst z = ∑ u, q (z,u) := by
  rw [base,sum_filter,Fintype.sum_prod_type]
  rw [sum_eq_single_of_mem z (mem_univ _)]
  · simp
  intro i _ hi
  exact sum_eq_zero fun _ _ => ite_eq_right hi

theorem row_prod (z : B) : row q Prod.fst F m z = ∑ u, C (q (z,u)*m (z,u)) * F (z,u) := by
  rw [row,sum_filter,Fintype.sum_prod_type]
  rw [sum_eq_single_of_mem z (mem_univ _)]
  · simp
  intro i _ hi
  exact sum_eq_zero fun _ _ => ite_eq_right hi

variable (p : Law A)

def noise (p : Law A) (q : B × Ω → ℝ) (z : (A × B) × Ω) := p.mass z.1.1 * q (z.1.2,z.2)

def forget (z : (A × B) × Ω) : B × Ω := (z.1.2,z.2)

theorem noise_base (a : A) (z : B) :
    base (noise p q) Prod.fst (a,z) = p.mass a * base q Prod.fst z := by
  rw [base_prod,base_prod,mul_sum]
  rfl

theorem noise_row (a : A) (z : B) :
    row (noise p q) Prod.fst (F ∘ forget) (m ∘ forget) (a,z) = C (p.mass a) * row q Prod.fst F m z := by
  rw [row_prod,row_prod,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  simp only [noise,Function.comp_apply,forget,mul_assoc,map_mul]

theorem noise_eq :
    determinant (noise p q) Prod.fst (F ∘ forget) (m ∘ forget) (H ∘ forget) =
      determinant q Prod.fst F m H := by
  rw [row_formula,row_formula,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun z _ => ?_
  have hp : ∑ a, C (p.mass a) = (1 : Direction) := by rw [← map_sum,p.total,map_one]
  conv_rhs =>
    rw [← one_mul (C _ * _)]
    lhs
    rw [← hp]
  rw [sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [noise_base,noise_row,noise_row]
  change _ * (_ - row _ _ _ ((fun _ => 1) ∘ forget) _ *
    row _ _ _ ((fun x => m x * H x) ∘ forget) _) = _
  rw [noise_row,noise_row,mul_inv,map_mul]
  have he := congrArg (C : ℝ →+* Direction) (inv_mul_cancel₀ (p.positive a).ne')
  rw [map_mul,map_one] at he
  linear_combination
    (C (base q Prod.fst z)⁻¹ * C (p.mass a) *
      (row q Prod.fst F m z * row q Prod.fst F H z -
        row q Prod.fst F (fun _ => 1) z * row q Prod.fst F (fun x => m x * H x) z)) * he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross
end

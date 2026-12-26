module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Positive.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Mean.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Label

/-! In the common and difference angles each folded leg has a real
amplitude and one common unit charge. Each horizontal edge contributes
one pair of real components and one pair of imaginary components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Positive

open StatisticalMechanics.PhaseDiagram XY NonGaussian.Bridge
open Arm (labels)

variable {I E : Type}

theorem overlap_double (z : Sample I) : overlap (doubleAngles I z) = profile z.2 := by
  funext i
  change 2 * re (z.1 i / z.2 i / (z.1 i * z.2 i)) = 2 * re (z.2 i * z.2 i)
  rw [div_right_comm,div_mul_eq_div_div,div_self',← div_mul_eq_div_div,one_div]
  simp [re]

theorem folded_double (z : Sample I) (i : Bool × I) :
    folded (doubleAngles I z) i = (z.1 i.2 : ℂ) * (coord z.2 i : ℂ) := by
  rcases i with ⟨(_|_),i⟩
  · change Complex.I * ((↑(z.1 i / z.2 i) : ℂ) - ↑(z.1 i * z.2 i)) =
      (z.1 i : ℂ) * ((2 * im (z.2 i) : ℝ) : ℂ)
    apply Complex.ext <;> simp [div_eq_mul_inv,im] <;> ring
  · change (↑(z.1 i / z.2 i) : ℂ) + ↑(z.1 i * z.2 i) =
      (z.1 i : ℂ) * ((2 * re (z.2 i) : ℝ) : ℂ)
    apply Complex.ext <;> simp [div_eq_mul_inv,re] <;> ring

theorem product_double (z : Sample I) (p : List (Bool × I)) :
    (p.map (folded (doubleAngles I z))).prod =
      (labels (p.map Prod.snd) z.1 : ℂ) * (monomial z.2 p : ℂ) := by
  induction p with
  | nil => simp [monomial]
  | cons i p ih =>
    rw [List.map_cons,List.prod_cons,folded_double,ih]
    change _ = ((z.1 i.2 * labels (p.map Prod.snd) z.1 : Circle) : ℂ) *
      ((coord z.2 i * monomial z.2 p : ℝ) : ℂ)
    rw [Circle.coe_mul,Complex.ofReal_mul]
    ring

theorem word_double (z : Sample I) (p n : List (Bool × I)) :
    word (folded (doubleAngles I z)) p n =
      atom (labels (p.map Prod.snd) / labels (n.map Prod.snd)) (p ++ n) z := by
  rw [word,product_double,product_double,map_mul,Complex.conj_ofReal,
    mul_mul_mul_comm,← Circle.coe_inv_eq_conj,← Circle.coe_mul,
    ← div_eq_mul_inv,← Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero]
  simp only [atom,ContinuousMap.coe_mk,monomial,List.map_append,List.prod_append]
  rfl

variable (g : Graph I E)

def ends (d : E × Bool) : List (Bool × I) := [(d.2,g.left d.1),(d.2,g.right d.1)]

theorem weight_double [Fintype E] (z : Sample I) :
    weight g (doubleAngles I z) =
      Real.exp (∑ d : E × Bool, g.coupling d.1 / 2 * atom (g.charge d.1) (ends g d) z) := by
  rw [weight,angleWeight,angleWeight,← Real.exp_add,← Finset.sum_add_distrib,Fintype.sum_prod_type]
  apply congrArg Real.exp
  refine Finset.sum_congr rfl fun e _ => ?_
  change g.coupling e * re (g.charge e (z.1 / z.2) * 1) +
    g.coupling e * re (g.charge e (z.1 * z.2) * 1) = _
  rw [map_div,map_mul,mul_one,mul_one,← mul_add,Fintype.sum_bool]
  have he := real_add_pair (g.charge e z.1) (g.charge e z.2) 1
  simp only [mul_one] at he
  rw [he,show g.charge e z.2 = z.2 (g.left e) / z.2 (g.right e) from rfl,real_div]
  simp only [atom,ContinuousMap.coe_mk,ends,monomial,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,coord]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Positive
end

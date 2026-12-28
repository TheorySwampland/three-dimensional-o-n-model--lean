module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bit.Entropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! For a pattern outside one digit compare the two masses by the
change in the local energy. No division by a branch weight is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bit

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy

def value (i : Bit) (a : Bool) : UniqueCFT.Entropy.Pattern {i} := fun _ => a

def mass (μ : ProbabilityMeasure (Bit → Bool)) (i : Bit) (a : Bool)
    {U : Finset Bit} (z : UniqueCFT.Entropy.Pattern U) :=
  μ.toMeasure.real (cylinder (value i a) ∩ cylinder z)

def Pair (μ : ProbabilityMeasure (Bit → Bool)) (i : Bit) (d : ℝ) : Prop :=
  ∀ (U : Finset Bit), i ∉ U → ∀ z : UniqueCFT.Entropy.Pattern U,
    mass μ i false z ≤ exp (2*d) * mass μ i true z ∧
    mass μ i true z ≤ exp (2*d) * mass μ i false z

variable {x y d : ℝ}

theorem distance (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : x ≤ exp (2*d)*y) :
    √x - √y ≤ d * √x := by
  have he : √x ≤ exp d * √y := by
    rw [← sq_le_sq₀ (sqrt_nonneg _) (by positivity),sq_sqrt hx,mul_pow,sq_sqrt hy,← exp_natCast_mul]
    simpa using hp
  have hv : exp (-d)*√x ≤ √y := by
    rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)]
    exact he
  linarith only [hv,mul_le_mul_of_nonneg_right (add_one_le_exp (-d)) (sqrt_nonneg x)]

theorem deficit (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : x ≤ exp (2*d)*y)
    (hq : y ≤ exp (2*d)*x) : x + y - 2*(√x*√y) ≤ d^2 * (x+y) := by
  rcases le_total (√x) (√y) with h|h
  · have hh := pow_le_pow_left₀ (sub_nonneg.mpr h) (distance hy hx hq) 2
    rw [mul_pow,sq_sqrt hy] at hh
    linarith only [hh,sq_sqrt hx,sq_sqrt hy,mul_nonneg (sq_nonneg d) hx]
  have hh := pow_le_pow_left₀ (sub_nonneg.mpr h) (distance hx hy hp) 2
  rw [mul_pow,sq_sqrt hx] at hh
  linarith only [hh,sq_sqrt hx,sq_sqrt hy,mul_nonneg (sq_nonneg d) hy]

theorem Pair.overlap {μ : ProbabilityMeasure (Bit → Bool)} {i : Bit}
    (h : Pair μ i d) {U : Finset Bit} (hi : i ∉ U) :
    reduction μ {i} U (value i false) (value i false) +
      reduction μ {i} U (value i true) (value i true) -
        2*reduction μ {i} U (value i false) (value i true) ≤
      d^2 * (reduction μ {i} U (value i false) (value i false) +
        reduction μ {i} U (value i true) (value i true)) := by
  simp only [reduction_apply,mul_self_sqrt measureReal_nonneg]
  rw [← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum fun z _ => deficit measureReal_nonneg measureReal_nonneg
    (h U hi z).1 (h U hi z).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bit
end

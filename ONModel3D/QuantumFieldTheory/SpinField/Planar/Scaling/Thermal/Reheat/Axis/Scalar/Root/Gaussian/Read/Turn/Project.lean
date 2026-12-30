module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Cubic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The sum over the two cubic orbits of strains is the projection onto the
symmetric matrices without trace. Hence it commutes with every orthogonal
map. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn

open QFTInfra.Foundation Matrix
open Stress.Fixed

/-- One strain of the orbit of a polarization. -/
def orbit (p : Part) (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) : Stress.Tensor :=
  cubeMatrix π s * polarization p * (cubeMatrix π s)ᵀ

/-- The strain which reads one component of the reconstructed tensor. -/
def part (p : Part) (i j : Fin 3) : Stress.Tensor :=
  projectCoefficient p • ∑ π : Equiv.Perm (Fin 3), ∑ s : Fin 3 → Bool,
    orbit p π s i j • orbit p π s

private def sign (b : Bool) : ℤ := if b then 1 else -1

private def even (i j : Fin 3) : ℤ := if i = j then (if i = 0 then 1 else if i = 1 then -1 else 0) else 0

private def odd (i j : Fin 3) : ℤ := if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0

private def total (P : Fin 3 → Fin 3 → ℤ) (i j k l : Fin 3) : ℤ :=
  ∑ π : Equiv.Perm (Fin 3), ∑ s : Fin 3 → Bool,
    (sign (s i) * sign (s j) * P (π i) (π j)) * (sign (s k) * sign (s l) * P (π k) (π l))

private def unit (i j : Fin 3) : ℤ := if i = j then 1 else 0

private theorem count : ∀ i j k l : Fin 3, 2 * total even i j k l + 3 * total odd i j k l =
    48 * (unit i k * unit j l + unit i l * unit j k) - 32 * (unit i j * unit k l) := by
  decide +kernel

private theorem sign_cast (b : Bool) : ((sign b : ℤ) : ℝ) = (Stress.direction b : ℝ) := by
  cases b <;> simp [sign,Stress.direction]

private theorem even_cast (i j : Fin 3) : ((even i j : ℤ) : ℝ) = polarization .diagonal i j := by
  fin_cases i <;> fin_cases j <;> simp [even,polarization]

private theorem odd_cast (i j : Fin 3) :
    ((odd i j : ℤ) : ℝ) = 2 * polarization .shear i j := by
  fin_cases i <;> fin_cases j <;> simp [odd,polarization]

private theorem unit_cast (i j : Fin 3) : ((unit i j : ℤ) : ℝ) = if i = j then 1 else 0 := by
  unfold unit
  split_ifs <;> simp

private theorem part_diagonal (i j k l : Fin 3) :
    part .diagonal i j k l = (total even i j k l : ℝ) / 48 := by
  have hc : projectCoefficient .diagonal = 1 / 48 := by
    norm_num [projectCoefficient,contraction,polarization,Fin.sum_univ_three]
  simp only [part,total,orbit,hc,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,
    cubeMatrix_conjugate,Int.cast_sum,Int.cast_mul,sign_cast,even_cast]
  ring

private theorem part_shear (i j k l : Fin 3) :
    part .shear i j k l = (total odd i j k l : ℝ) / 32 := by
  have hc : projectCoefficient .shear = 1 / 8 := by
    norm_num [projectCoefficient,contraction,polarization,Fin.sum_univ_three]
  simp only [part,total,orbit,hc,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,
    cubeMatrix_conjugate,Int.cast_sum,Int.cast_mul,sign_cast,odd_cast]
  rw [Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Finset.mul_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- The strain of both orbits. -/
def strain (i j : Fin 3) : Stress.Tensor := part .diagonal i j + part .shear i j

theorem strain_apply (i j k l : Fin 3) : strain i j k l =
    ((if i = k then 1 else 0) * (if j = l then 1 else 0) +
      (if i = l then 1 else 0) * (if j = k then 1 else 0)) / 2 -
        (if i = j then 1 else 0) * (if k = l then 1 else 0) / (3:ℝ) := by
  have h : (2 * total even i j k l + 3 * total odd i j k l : ℝ) =
      48 * (unit i k * unit j l + unit i l * unit j k) - 32 * (unit i j * unit k l) := by
    exact_mod_cast count i j k l
  simp only [unit_cast] at h
  rw [strain,Matrix.add_apply,part_diagonal,part_shear]
  linarith

/-- The strain of a component transforms as a tensor of rank two. -/
theorem strain_turn {O : Stress.Tensor} (hO : Oᵀ * O = 1) (i j : Fin 3) :
    Oᵀ * strain i j * O = ∑ a, ∑ b, (O i a * O j b) • strain a b := by
  have h : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  have h₁ (i j : Fin 3) : ∑ a, O i a * O j a = if i = j then 1 else 0 := by
    have := congrFun (congrFun h i) j
    simpa only [Matrix.mul_apply,transpose_apply,Matrix.one_apply] using this
  have h₂ (i j : Fin 3) : ∑ a, O a i * O a j = if i = j then 1 else 0 := by
    have := congrFun (congrFun hO i) j
    simpa only [Matrix.mul_apply,transpose_apply,Matrix.one_apply] using this
  ext k l
  have e₁ : (Oᵀ * strain i j * O) k l = (O i k * O j l + O j k * O i l) / 2 -
      (if i = j then 1 else 0) * (∑ c, O c k * O c l) / 3 := by
    simp only [Matrix.mul_apply,transpose_apply,strain_apply,Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have e₂ : (∑ a, ∑ b, (O i a * O j b) • strain a b) k l =
      (O i k * O j l + O i l * O j k) / 2 -
        (∑ a, O i a * O j a) * (if k = l then 1 else 0) / 3 := by
    simp only [Matrix.sum_apply,Fin.sum_univ_three]
    fin_cases k <;> fin_cases l <;> simp [strain_apply] <;> ring
  rw [e₁,e₂,h₁,h₂]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn
end

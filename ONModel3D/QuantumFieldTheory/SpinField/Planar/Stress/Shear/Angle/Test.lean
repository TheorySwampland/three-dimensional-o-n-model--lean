module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle.Mixed
import Mathlib.Tactic.Module

/-! A vector of three angular derivatives. Its normal component is
minus one third of the sum of the two axial accelerations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle

open QFTInfra.Foundation QFTInfra.CFT Stress.Geometry
open Real Filter Matrix
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Point 2 → E}

def test (F : Point 2 → E) : Fin 3 → E :=
  ![(1 / 3 : ℝ) • trace F, first F (e 0) (e 1), first F (e 0) (e 2)]

theorem test_zero (F : Point 2 → E) : test F 0 = (1 / 3 : ℝ) • trace F := rfl

theorem test_one (F : Point 2 → E) : test F 1 = first F (e 0) (e 1) := rfl

theorem test_two (F : Point 2 → E) : test F 2 = first F (e 0) (e 2) := rfl

theorem trace_twist (hf : Regular F) :
    test (twist 0 1 F) 1 + test (twist 0 2 F) 2 = trace F := by
  rw [test_one, test_two, first_reverse hf (by decide), first_reverse hf (by decide), trace, neg_add]

theorem test_twist_self (F : Point 2 → E) (i j : Fin 3) : test (twist i i F) j = 0 := by
  rw [twist_zero]
  fin_cases j <;> simp [test, trace, first, second, Function.comp_def]

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U : Point 2 → H}

def mass (A : Fin 3 → H) : ℝ := ∑ i, ‖A i‖ ^ 2

omit [InnerProductSpace ℝ H] in
theorem mass_nonneg (A : Fin 3 → H) : 0 ≤ mass A :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem mass_first (U : Point 2 → H) :
    ‖first U (e 0) (e 1)‖ ^ 2 ≤ mass (test U) :=
  Finset.single_le_sum (f := fun i => ‖test U i‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ (1 : Fin 3))

def rotationSum (U : Point 2 → H) : ℝ :=
  ∑ i, ∑ j, ⟪test U i, test (twist i j U) j⟫

private theorem rotation_terms (hf : Regular U)
    (he : ∀ i j, ⟪test U j, test (twist j i U) i⟫ = ⟪test U i, test (twist i j U) j⟫) :
    rotationSum U = 2 * ‖first U (e 0) (e 1)‖ ^ 2 + (2 / 3 : ℝ) * ‖trace U‖ ^ 2 := by
  have h₀ : ⟪test U 0, test (twist 0 1 U) 1⟫ + ⟪test U 0, test (twist 0 2 U) 2⟫ =
      1 / 3 * ‖trace U‖ ^ 2 := by
    rw [← inner_add_right, trace_twist hf, test_zero, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
  have h₁ : ⟪test U 1, test (twist 1 2 U) 2⟫ = ‖first U (e 0) (e 1)‖ ^ 2 := by
    rw [test_one, test_two, tangent_twist hf (by decide) (by decide) (by decide),
      real_inner_self_eq_norm_sq]
  simp only [rotationSum, Fin.sum_univ_three, test_twist_self, inner_zero_right]
  rw [he 0 1, he 0 2, he 1 2]
  linarith only [h₀, h₁]

theorem rotation_identity (hf : Regular U) (hi : Isotropic U) (hs : Skew U)
    (he : ∀ i j, ⟪test U j, test (twist j i U) i⟫ = ⟪test U i, test (twist i j U) j⟫) :
    rotationSum U = 3 * mass (test U) + 8 / 9 * deficit U := by
  have heq := hi.first_sq hf (pair_e (show (0 : Fin 3) ≠ 2 by decide))
    (pair_e (show (0 : Fin 3) ≠ 1 by decide))
  rw [rotation_terms hf he, mass, Fin.sum_univ_three, test_zero, test_one, test_two,
    norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  linarith only [heq, trace_norm hf hi hs]

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle
end

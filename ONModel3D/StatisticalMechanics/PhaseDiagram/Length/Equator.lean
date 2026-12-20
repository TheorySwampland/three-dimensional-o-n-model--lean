module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.NullForm
import Mathlib.MeasureTheory.Group.Integral

/-! Complex moments of a linear form on the equator of a fixed pole,
embedding/charge-axis.md, line 59. The fixed group moves the input
pole by left translation, as in Length.Stabilizer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length

open MeasureTheory

variable {N : ℕ+} {i j : Fin N}

def equatorMoment (i j : Fin N) (F : SpinSpace N →ₗ[ℝ] ℂ) (n : ℕ) : ℂ :=
  ∫ g : ↥(fixGroup i), (F (spinAction g.val (pole j)))^n ∂(uniformFix i).toMeasure

theorem continuous_equator (i j : Fin N) (F : SpinSpace N →ₗ[ℝ] ℂ) :
    Continuous (fun g : ↥(fixGroup i) => F (spinAction g.val (pole j))) :=
  F.continuous_of_finiteDimensional.comp
    ((continuous_fixAction i).comp (continuous_id'.prodMk continuous_const))

theorem integral_fixAction_apply (i : Fin N) (F : SpinSpace N → ℂ)
    (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (hU : U (pole i) = pole i) (x : SpinSpace N) :
    (∫ g : ↥(fixGroup i), F (spinAction g.val (U x)) ∂(uniformFix i).toMeasure) =
      ∫ g : ↥(fixGroup i), F (spinAction g.val x) ∂(uniformFix i).toMeasure := by
  obtain ⟨h,he⟩ := exists_fixGroup (i := i) U hU
  have hmul (g : ↥(fixGroup i)) : spinAction (h * g).val x = spinAction g.val (U x) := by
    rw [Subgroup.coe_mul,spinAction_mul_apply,he]
  simpa only [hmul] using integral_mul_left_eq_self (μ := (uniformFix i).toMeasure)
    (fun g => F (spinAction g.val x)) h

theorem equatorMoment_zero (i j : Fin N) (F : SpinSpace N →ₗ[ℝ] ℂ) :
    equatorMoment i j F 0 = 1 := by
  simp [equatorMoment]

theorem equatorMoment_one (hij : i ≠ j) (F : SpinSpace N →ₗ[ℝ] ℂ) :
    equatorMoment i j F 1 = 0 := by
  obtain ⟨U,hu,hj⟩ := exists_fix_of_norm_eq i (x := pole j) (y := -pole j)
    (norm_neg _).symm (by simp [pole_apply,hij])
  have he := integral_fixAction_apply i F U hu (pole j)
  simp only [hj,map_neg,integral_neg] at he
  rw [equatorMoment]
  simp only [pow_one]
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  rw [two_mul,mul_zero]
  exact (congrArg (fun z => z + _) he.symm).trans (neg_add_cancel _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length
end
